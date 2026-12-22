#include "MenuHandler.h"

#include "AlchemistWindow.h"
#include "AlchemistEngine.h"
#include "DeveloperTestHub.h"
#include "IngredientTracker.h"
#include "PotionConfirmation.h"
#include "PluginPaths.h"
#include "main.h"

#include "RE/Skyrim.h"
#include "RE/B/BSInputDeviceManager.h"
#include "RE/B/ButtonEvent.h"
#include "RE/B/BSWin32MouseDevice.h"
#include "RE/M/MenuCursor.h"
#include "RE/M/MouseMoveEvent.h"

#include <atomic>
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <mutex>
#include <map>
#include <set>
#include <limits>
#include <fstream>
#include <chrono>
#include <optional>
#include <sstream>
#include <utility>
#include "RE/F/FxDelegate.h"
#include "RE/G/GFxValue.h"
#include "RE/M/Misc.h"

namespace alchemist::menu {
	namespace {
		void QueueRecalculation(bool a_force = false);
		std::atomic_uint64_t menuGeneration = 0;
		std::atomic_bool nativeAlchemyOpen = false;
		std::atomic_bool confirmationQueued = false;
		std::atomic_bool inventoryEventObserved = false;
		CursorSnapshot nativeCursorSnapshot{};
		bool nativeCursorValid = false;
		std::mutex nativeCursorMutex;

		void QueueConfirmationDrainTask(std::uint64_t a_generation)
		{
			if (kDeveloper.GetValue() != 1) {
				confirmationQueued.store(false, std::memory_order_release);
				return;
			}
			auto* taskInterface = SKSE::GetTaskInterface();
			if (!taskInterface) {
				confirmationQueued.store(false, std::memory_order_release);
				return;
			}
			taskInterface->AddTask([a_generation]() {
				const bool currentMenu = nativeAlchemyOpen.load(std::memory_order_acquire) &&
					a_generation == menuGeneration.load(std::memory_order_acquire);
				if (!currentMenu) {
					confirmationQueued.store(false, std::memory_order_release);
					return;
				}
				if (!confirmations::IsDrainReady()) {
					QueueConfirmationDrainTask(a_generation);
					return;
				}
				confirmationQueued.store(false, std::memory_order_release);
				initAlchemist();
				confirmations::DrainPendingConfirmations(player);
			});
		}

		void QueueConfirmationRecording()
		{
			if (kDeveloper.GetValue() != 1) {
				return;
			}
			bool expected = false;
			if (!confirmationQueued.compare_exchange_strong(expected, true)) {
				return;
			}

			const auto generation = menuGeneration.load(std::memory_order_acquire);
			QueueConfirmationDrainTask(generation);
		}

		void CaptureNativeCursor()
		{
			auto* menuCursor = RE::MenuCursor::GetSingleton();
			if (!menuCursor) {
				std::scoped_lock lock(nativeCursorMutex);
				nativeCursorValid = false;
				return;
			}

			const auto& cursorData = menuCursor->GetRuntimeData();
			if (!std::isfinite(cursorData.cursorPosX) || !std::isfinite(cursorData.cursorPosY) ||
				!std::isfinite(cursorData.screenWidthX) || !std::isfinite(cursorData.screenWidthY) ||
				cursorData.screenWidthX <= 0.0f || cursorData.screenWidthY <= 0.0f ||
				cursorData.cursorPosX < 0.0f || cursorData.cursorPosY < 0.0f ||
				cursorData.cursorPosX > cursorData.screenWidthX || cursorData.cursorPosY > cursorData.screenWidthY) {
				std::scoped_lock lock(nativeCursorMutex);
				nativeCursorValid = false;
				return;
			}

		const CursorSnapshot cursorSnapshot{
			.x = cursorData.cursorPosX,
			.y = cursorData.cursorPosY,
			.width = cursorData.screenWidthX,
			.height = cursorData.screenWidthY
		};
		std::scoped_lock lock(nativeCursorMutex);
		nativeCursorSnapshot = cursorSnapshot;
		nativeCursorValid = true;
		}

		void ResetNativeCursor()
		{
			std::scoped_lock lock(nativeCursorMutex);
			nativeCursorValid = false;
		}

		bool IsAlchemySubMenu(const RE::CraftingSubMenus::CraftingSubMenu* a_submenu)
		{
			if (!a_submenu) {
				return false;
			}
			const auto vtable = *reinterpret_cast<const std::uintptr_t*>(a_submenu);
			for (const auto& vtableAddress : RE::CraftingSubMenus::CraftingSubMenus::AlchemyMenu::VTABLE) {
				if (vtable == vtableAddress.address()) {
					return true;
				}
			}
			return false;
		}

		bool IsAlchemyMenuActive()
		{
			auto* uiInterface = RE::UI::GetSingleton();
			if (!uiInterface) {
				return false;
			}
			auto craftingMenu = uiInterface->GetMenu<RE::CraftingMenu>();
			return craftingMenu && IsAlchemySubMenu(craftingMenu->GetCraftingSubMenu());
		}

		// Lilya auto-alchemy experiment. All native calls are made on SKSE's task thread.
		// The supplied craftingmenu.swf uses GameDelegate.call("ChooseItem",[index])
		// and GameDelegate.call("CraftButtonPress",[]). Its GameDelegate prepends
		// a numeric response ID before forwarding to ExternalInterface.call.
		enum class AutoMode : int { Off, Select, Single, Batch };
		std::atomic<AutoMode> autoMode{ AutoMode::Off };
		std::atomic_uint64_t lastAutoRecipeGeneration{ (std::numeric_limits<std::uint64_t>::max)() };
		std::atomic_int autoCrafted{ 0 };
		std::atomic_bool autoPending{ false };
		std::atomic_uint64_t autoRequestSerial{ 0 };
		std::atomic<const char*> autoMessage{ "Ready" };
		std::atomic_uint autoLastKey{ 0 };
		std::atomic_bool autoConfirming{ false };
		std::atomic_bool autoVerificationQueued{ false };
		std::atomic_int64_t autoNextVerificationMs{ 0 };
		std::atomic_int64_t autoEarliestNewRequestMs{ 0 };
		std::atomic_uint64_t autoRound{ 0 };
		// Give Skyrim time to publish the inventory transaction. No sleeping or
		// recursive task queues: one deferred check at most every 100 ms.
		constexpr std::int64_t kFirstVerificationDelayMs = 150;
		constexpr std::int64_t kVerificationIntervalMs = 100;
		constexpr std::int64_t kVerificationTimeoutMs = 3000;

		std::int64_t AutoNowMs()
		{
			return std::chrono::duration_cast<std::chrono::milliseconds>(
				std::chrono::steady_clock::now().time_since_epoch()).count();
		}

		// Static string literals only; safe to display from the render thread.
		void WriteAutoLog(const char* message) noexcept
		{
			try {
				static std::mutex logMutex;
				std::scoped_lock lock(logMutex);
				const auto directory = paths::GetPluginDirectory();
				if (!directory.empty()) {
					std::ofstream log(directory / "LilyaUltimateAlchemy.log", std::ios::app);
					log << message << " | crafted=" << autoCrafted.load()
						<< " | lastKey=" << autoLastKey.load() << '\n';
				}
			} catch (...) {
				// Diagnostics must never prevent normal alchemy.
			}
		}
		void SetAutoStatus(const char* message) noexcept
		{
			autoMessage.store(message);
			WriteAutoLog(message);
		}
		constexpr int kAutoBatchLimit = 30; // conservative first in-game test
		using NativeAlchemy = RE::CraftingSubMenus::CraftingSubMenus::AlchemyMenu;

		void StopAuto(const char* reason = nullptr)
		{
			const auto previous = autoMode.exchange(AutoMode::Off);
			const bool pending = autoPending.exchange(false);
			if (autoConfirming.exchange(false)) {
				// A submitted native callback cannot be undone. Prevent a second
				// start while it may still be applying inventory changes.
				autoEarliestNewRequestMs.store(AutoNowMs() + kVerificationTimeoutMs);
			}
			autoRequestSerial.fetch_add(1);
			if (reason) {
				SetAutoStatus(reason);
			} else if (previous != AutoMode::Off || pending) {
				SetAutoStatus("Alchemy menu closed");
			}
		}

		bool GetNativeAlchemy(RE::GPtr<RE::CraftingMenu>& menu, NativeAlchemy*& alchemy)
		{
			auto* nativeUI = RE::UI::GetSingleton();
			if (!nativeUI || !nativeAlchemyOpen.load() || !ui::IsVisible() ||
				nativeUI->IsMenuOpen("MessageBoxMenu")) {
				return false;
			}
			auto craftingMenu = nativeUI->GetMenu<RE::CraftingMenu>();
			if (!craftingMenu || !IsAlchemySubMenu(craftingMenu->GetCraftingSubMenu())) {
				return false;
			}
			menu = craftingMenu;
			alchemy = static_cast<NativeAlchemy*>(craftingMenu->GetCraftingSubMenu());
			return menu && menu->fxDelegate && menu->uiMovie;
		}

		bool ChooseNativeIngredient(std::uint32_t formID)
		{
			RE::GPtr<RE::CraftingMenu> menu;
			NativeAlchemy* alchemy = nullptr;
			if (!GetNativeAlchemy(menu, alchemy) || autoMode.load() == AutoMode::Off) {
				return false;
			}
			for (std::uint32_t index = 0; index < alchemy->ingredientEntries.size(); ++index) {
				const auto& entry = alchemy->ingredientEntries[index];
				if (entry.ingredient && entry.ingredient->object &&
					entry.ingredient->object->GetFormID() == formID) {
					// Arg0 is a response ID, arg1 is the native list index.
					const RE::GFxValue arguments[] = { RE::GFxValue(0.0), RE::GFxValue(static_cast<double>(index)) };
					menu->fxDelegate->Callback(menu->uiMovie.get(), "ChooseItem", arguments, 2);
					return true;
				}
			}
			return false;
		}

		bool SelectNativeRecipe(const std::vector<std::uint32_t>& desired)
		{
			// Preserve selection order (some alchemy effects depend on it).
			auto selected = GetSelectedIngredientFormIDsInSelectionOrder();
			if (selected == desired) {
				return true;
			}
			if (selected.size() > 3 || desired.size() < 2 || desired.size() > 3) {
				SetAutoStatus("Invalid native selection size");
				return false;
			}
			while (!selected.empty()) {
				const auto form = selected.back();
				selected.pop_back();
				if (!ChooseNativeIngredient(form) || GetSelectedIngredientFormIDsInSelectionOrder() != selected) {
					SetAutoStatus("Native deselection did not match");
					return false;
				}
			}
			for (const auto form : desired) {
				selected.push_back(form);
				if (!ChooseNativeIngredient(form) || GetSelectedIngredientFormIDsInSelectionOrder() != selected) {
					SetAutoStatus("Native ingredient selection did not match");
					return false;
				}
			}
			return true;
		}

		struct AutoInventory {
			std::map<std::uint32_t, std::int64_t> counts;
			std::int64_t potions = 0;
			bool valid = false;
		};

		AutoInventory CaptureAutoInventory()
		{
			AutoInventory result;
			auto* pc = RE::PlayerCharacter::GetSingleton();
			if (!pc) {
				return result;
			}
			const auto inventory = pc->GetInventory();
			for (const auto& [form, entry] : inventory) {
				if (!form || entry.first <= 0) {
					continue;
				}
				if (form->Is(RE::FormType::Ingredient)) {
					result.counts.emplace(form->GetFormID(), entry.first);
				} else if (form->Is(RE::FormType::AlchemyItem)) {
					result.potions += entry.first;
				}
			}
			result.valid = true;
			return result;
		}

		std::int64_t GetCount(const AutoInventory& inventory, std::uint32_t form)
		{
			const auto found = inventory.counts.find(form);
			return found == inventory.counts.end() ? 0 : found->second;
		}

		struct PendingAutoCraft {
			AutoInventory before;
			std::vector<std::uint32_t> desired;
			AutoMode mode;
			std::uint64_t serial;
			std::uint64_t menu;
			std::int64_t deadline;
		};
		std::optional<PendingAutoCraft> pendingAutoCraft; // SKSE task thread only

		void LogAutoInventoryDelta(const PendingAutoCraft& craft, const AutoInventory& after)
		{
			try {
				std::ostringstream line;
				line << "Verification inventory: valid=" << after.valid
					<< " potionDelta=" << (after.potions - craft.before.potions);
				for (auto id : craft.desired) {
					line << " ingredient=" << id
						<< " spent=" << (GetCount(craft.before, id) - GetCount(after, id));
				}
				WriteAutoLog(line.str().c_str());
			} catch (...) {
				// Optional diagnostics.
			}
		}

		void VerifyPendingAutoCraft(std::uint64_t serial)
		{
			if (!autoConfirming.load() || serial != autoRequestSerial.load() ||
				!pendingAutoCraft || pendingAutoCraft->serial != serial) {
				return;
			}
			const auto& craft = *pendingAutoCraft;
			if (craft.menu != menuGeneration.load() || !nativeAlchemyOpen.load() ||
				!ui::IsVisible() || craft.mode != autoMode.load()) {
				pendingAutoCraft.reset();
				StopAuto("Craft verification cancelled: menu changed");
				return;
			}
			const auto after = CaptureAutoInventory();
			const bool confirmed = after.valid && after.potions > craft.before.potions &&
				std::all_of(craft.desired.begin(), craft.desired.end(), [&](auto id) {
					return GetCount(craft.before, id) - GetCount(after, id) == 1;
				});
			if (!confirmed) {
				if (AutoNowMs() >= craft.deadline) {
					LogAutoInventoryDelta(craft, after);
					pendingAutoCraft.reset();
					StopAuto("Craft verification timed out; no retry");
				}
				return;
			}
			const auto mode = craft.mode;
			LogAutoInventoryDelta(craft, after);
			pendingAutoCraft.reset();
			if (serial != autoRequestSerial.load() || autoMode.load() != mode ||
				!autoConfirming.exchange(false)) {
				return;
			}
			const auto count = autoCrafted.fetch_add(1) + 1;
			if (mode == AutoMode::Single || count >= kAutoBatchLimit) {
				StopAuto(mode == AutoMode::Single ? "Lilya: one potion crafted" : "Lilya: 30 potion test limit reached");
				return;
			}
			// Reject older recalculation callbacks and require a fresh post-craft list.
			autoRound.fetch_add(1);
			lastAutoRecipeGeneration.store(engine::GetRecipeCacheGeneration());
			if (serial == autoRequestSerial.load() && autoMode.load() == mode) {
				SetAutoStatus("Potion confirmed; recalculating next recipe");
				QueueRecalculation(true);
			}
		}

		void AutoCraftStep()
		{
			const auto mode = autoMode.load();
			if (mode == AutoMode::Off || autoConfirming.load()) {
				return;
			}
			RE::GPtr<RE::CraftingMenu> menu;
			NativeAlchemy* alchemy = nullptr;
			if (!GetNativeAlchemy(menu, alchemy)) {
				StopAuto("Lilya: alchemy menu not ready");
				return;
			}
			if (engine::GetCalculationProgress().isUpdating) {
				SetAutoStatus("Waiting for recipe calculation");
				return;
			}
			if (engine::IsRecipeListStale()) {
				StopAuto("Lilya: recipe list is stale");
				return;
			}
			const auto generation = engine::GetRecipeCacheGeneration();
			if (lastAutoRecipeGeneration.exchange(generation) == generation) {
				// Another completion callback may be queued for this same recipe generation.
				SetAutoStatus("Waiting for a new recipe list");
				return;
			}
			SetAutoStatus("Checking current inventory and recipes");
			// Re-evaluate the native inventory and the original mod's protection rules.
			initAlchemist();
			const auto before = CaptureAutoInventory();
			if (!before.valid) {
				StopAuto("Lilya: inventory unavailable");
				return;
			}
			std::set<std::uint32_t> allowed;
			for (const auto& ingredient : ingredients) {
				if (ingredient.nativeIngredient) {
					const auto id = ingredient.nativeIngredient->GetFormID();
					if (GetCount(before, id) > 0) {
						allowed.insert(id);
					}
				}
			}
			const auto recipes = engine::GetCachedRecipes();
			const engine::RecipeResult* best = nullptr;
			for (const auto& recipe : recipes) {
				const auto& ids = recipe.ingredientFormIDs;
				if (ids.size() < 2 || ids.size() > 3 || recipe.displayedValue < 0 || !std::isfinite(recipe.calculatedValue)) {
					continue;
				}
				std::set<std::uint32_t> distinct(ids.begin(), ids.end());
				if (distinct.size() != ids.size() || !std::all_of(ids.begin(), ids.end(), [&](auto id) {
					return allowed.contains(id);
				})) {
					continue;
				}
				if (!best || recipe.calculatedValue > best->calculatedValue) {
					best = &recipe;
				}
			}
			if (!best) {
				StopAuto("Lilya: no craftable recipes");
				return;
			}
			SetAutoStatus("Selecting highest value ingredients");
			const auto desired = best->ingredientFormIDs;
			if (!SelectNativeRecipe(desired)) {
				StopAuto(autoMessage.load()); // retain precise selection failure
				return;
			}
			if (mode == AutoMode::Select) {
				StopAuto("Lilya: best recipe selected");
				return;
			}
			// Do not craft if a new menu appeared, the user stopped, or selection changed.
			if (autoMode.load() != mode || !GetNativeAlchemy(menu, alchemy) ||
				GetSelectedIngredientFormIDsInSelectionOrder() != desired) {
				StopAuto("Lilya: craft cancelled");
				return;
			}
			const auto serial = autoRequestSerial.load();
			const auto now = AutoNowMs();
			pendingAutoCraft.emplace(PendingAutoCraft{ before, desired, mode, serial,
				menuGeneration.load(), now + kVerificationTimeoutMs });
			autoNextVerificationMs.store(now + kFirstVerificationDelayMs);
			autoConfirming.store(true);
			if (serial != autoRequestSerial.load() || autoMode.load() != mode) {
				pendingAutoCraft.reset();
				StopAuto("Craft cancelled before native callback");
				return;
			}
			SetAutoStatus("Invoking native craft; waiting for inventory update");
			const RE::GFxValue response(0.0);
			menu->fxDelegate->Callback(menu->uiMovie.get(), "CraftButtonPress", &response, 1);
			// No second craft, even on timeout, until the current one is verified.
		}

		bool HandleAutoKey(const RE::ButtonEvent& event)
		{
			// DirectInput scan codes F7/F8/F9/F10; only while the alchemy overlay is open.
			const auto key = event.GetIDCode();
			if (key < 0x41 || key > 0x44) {
				return false;
			}
			autoLastKey.store(key);
			if (!event.IsDown()) {
				return true;
			}
			if (key == 0x43) {
				RequestAutoAction(AutoAction::Stop);
				return true;
			}
			if (ui::IsSearchInputFocused()) {
				SetAutoStatus("Shortcut ignored: search has focus");
				return false;
			}
			RequestAutoAction(key == 0x44 ? AutoAction::Single :
				key == 0x41 ? AutoAction::Select : AutoAction::Batch);
			return true;
		}

		class InputHandler final : public RE::BSTEventSink<RE::InputEvent*> {
		public:
			RE::BSEventNotifyControl ProcessEvent(RE::InputEvent* const* a_event,
				RE::BSTEventSource<RE::InputEvent*>*) override
			{
				if (!a_event || !*a_event || !ui::IsVisible()) {
					return RE::BSEventNotifyControl::kContinue;
				}

				const bool leftMouseButtonDownAtStart = ui::IsLeftMouseButtonDown();
				bool stopMousePropagation = false;
				bool stopKeyboardPropagation = false;
				bool mouseMoveEventPresent = false;
				bool heldLeftButtonEventPresent = false;
				for (auto* event = *a_event; event; event = event->next) {
					if (event->GetEventType() == RE::INPUT_EVENT_TYPE::kMouseMove) {
						mouseMoveEventPresent = true;
						CaptureNativeCursor();
						continue;
					}
					if (event->GetEventType() == RE::INPUT_EVENT_TYPE::kButton) {
						CaptureNativeCursor();
					}
					if (event->GetEventType() == RE::INPUT_EVENT_TYPE::kChar) {
						if (const auto* charEvent = event->AsCharEvent()) {
							ui::AddInputCharacter(charEvent->keyCode);
						}
						stopKeyboardPropagation = stopKeyboardPropagation || ui::IsSearchInputFocused();
						continue;
					}
					if (event->GetEventType() != RE::INPUT_EVENT_TYPE::kButton) {
						continue;
					}

					auto* buttonEvent = event->AsButtonEvent();
					if (buttonEvent && buttonEvent->GetDevice() == RE::INPUT_DEVICE::kKeyboard) {
						if (HandleAutoKey(*buttonEvent)) {
							stopKeyboardPropagation = true;
							continue;
						}
						ui::AddInputKey(buttonEvent->GetIDCode(), buttonEvent->IsPressed());
						stopKeyboardPropagation = stopKeyboardPropagation || ui::IsSearchInputFocused();
						continue;
					}
					if (buttonEvent && buttonEvent->GetDevice() == RE::INPUT_DEVICE::kMouse) {
						const auto buttonID = buttonEvent->GetIDCode();
						const bool leftButton = buttonID == static_cast<std::uint32_t>(RE::BSWin32MouseDevice::Key::kLeftButton);
						if (leftButton && buttonEvent->IsHeld()) {
							heldLeftButtonEventPresent = true;
						}
						if (leftButton) {
							ui::SetLeftMouseButtonDown(buttonEvent->IsPressed());
						}
						if (buttonEvent->IsPressed()) {
							switch (buttonID) {
							case RE::BSWin32MouseDevice::Key::kWheelUp:
								ui::AddMouseWheel(1.0f);
								break;
							case RE::BSWin32MouseDevice::Key::kWheelDown:
								ui::AddMouseWheel(-1.0f);
								break;
							default:
								break;
							}
						}
						const auto cursorOverWindow = ui::IsCursorOverWindow();
						stopMousePropagation = stopMousePropagation || cursorOverWindow;
						continue;
					}
					stopKeyboardPropagation = stopKeyboardPropagation || ui::IsSearchInputFocused();
				}

				const bool activeLeftDrag = leftMouseButtonDownAtStart || heldLeftButtonEventPresent;
				const bool forwardNativeMouseMotion = activeLeftDrag && mouseMoveEventPresent;
				if (forwardNativeMouseMotion) {
					stopMousePropagation = false;
				}
				const bool stopPropagation = stopKeyboardPropagation || stopMousePropagation;
				return stopPropagation ? RE::BSEventNotifyControl::kStop : RE::BSEventNotifyControl::kContinue;
			}
		};

		class MenuOpenCloseHandler final : public RE::BSTEventSink<RE::MenuOpenCloseEvent> {
		public:
			RE::BSEventNotifyControl ProcessEvent(const RE::MenuOpenCloseEvent* a_event,
				RE::BSTEventSource<RE::MenuOpenCloseEvent>*) override
			{
				if (!a_event || a_event->menuName != RE::CraftingMenu::MENU_NAME) {
					return RE::BSEventNotifyControl::kContinue;
				}
				if (!a_event->opening) {
					StopAuto();
					nativeAlchemyOpen.store(false, std::memory_order_release);
					ResetNativeCursor();
					menuGeneration.fetch_add(1, std::memory_order_acq_rel);
					devhub::OnMenuClosed();
					ui::SetVisible(false);
					engine::NotifyAlchemyMenuClosed();
					return RE::BSEventNotifyControl::kContinue;
				}

				auto* uiInterface = RE::UI::GetSingleton();
				if (!uiInterface) {
					return RE::BSEventNotifyControl::kContinue;
				}
				auto craftingMenu = uiInterface->GetMenu<RE::CraftingMenu>();
				if (!craftingMenu) {
					return RE::BSEventNotifyControl::kContinue;
				}

				auto* submenu = craftingMenu->GetCraftingSubMenu();
				if (!submenu) {
					return RE::BSEventNotifyControl::kContinue;
				}
				const bool isAlchemyMenu = IsAlchemySubMenu(submenu);
				if (isAlchemyMenu) {
					nativeAlchemyOpen.store(true, std::memory_order_release);
					CaptureNativeCursor();
					menuGeneration.fetch_add(1, std::memory_order_acq_rel);
					ui::SetVisible(true);
					engine::NotifyAlchemyMenuOpened();
					if (kProtectIngredients.GetValue() != 0) {
						tracker::RefreshDetection();
					}
					QueueRecalculation();
				} else {
					nativeAlchemyOpen.store(false, std::memory_order_release);
					menuGeneration.fetch_add(1, std::memory_order_acq_rel);
					ui::SetVisible(false);
					engine::NotifyAlchemyMenuClosed();
				}
				return RE::BSEventNotifyControl::kContinue;
			}
		};

		class InventoryChangeHandler final : public RE::BSTEventSink<RE::TESContainerChangedEvent> {
		public:
			RE::BSEventNotifyControl ProcessEvent(const RE::TESContainerChangedEvent* a_event,
				RE::BSTEventSource<RE::TESContainerChangedEvent>*) override
			{
				const bool menuActive = IsAlchemyMenuActive();
				if (!a_event || (!nativeAlchemyOpen.load(std::memory_order_acquire) && !menuActive && !confirmations::IsObservationCaptureActive())) {
					return RE::BSEventNotifyControl::kContinue;
				}
				bool expected = false;
				inventoryEventObserved.compare_exchange_strong(expected, true, std::memory_order_acq_rel);
				if (!nativeAlchemyOpen.load(std::memory_order_acquire) && menuActive) {
					nativeAlchemyOpen.store(true, std::memory_order_release);
					menuGeneration.fetch_add(1, std::memory_order_acq_rel);
					engine::NotifyAlchemyMenuOpened();
				}

				auto* player = RE::PlayerCharacter::GetSingleton();
				if (!player) {
					return RE::BSEventNotifyControl::kContinue;
				}
				const auto playerFormID = player->GetFormID();
				const bool addedToPlayer = a_event->newContainer == playerFormID && a_event->oldContainer != playerFormID;
				const bool removedFromPlayer = a_event->oldContainer == playerFormID && a_event->newContainer != playerFormID;
				if (!addedToPlayer && !removedFromPlayer) {
					return RE::BSEventNotifyControl::kContinue;
				}

				auto* form = RE::TESForm::LookupByID(a_event->baseObj);
				if (!form || (!form->Is(RE::FormType::Ingredient) && !form->Is(RE::FormType::AlchemyItem) && !form->Is(RE::FormType::Armor))) {
					return RE::BSEventNotifyControl::kContinue;
				}
				const auto eventCount = static_cast<std::int64_t>(a_event->itemCount);
				if (eventCount == 0) {
					return RE::BSEventNotifyControl::kContinue;
				}
				const auto eventMagnitude = eventCount < 0 ? -eventCount : eventCount;
				if (kDeveloper.GetValue() == 1) {
					confirmations::ObserveInventoryChange(
						form->GetFormID(),
						addedToPlayer ? eventMagnitude : -eventMagnitude);
					QueueConfirmationRecording();
				}
				QueueRecalculation();
				return RE::BSEventNotifyControl::kContinue;
			}
		};

		class EquipChangeHandler final : public RE::BSTEventSink<RE::TESEquipEvent> {
		public:
			RE::BSEventNotifyControl ProcessEvent(const RE::TESEquipEvent* a_event,
				RE::BSTEventSource<RE::TESEquipEvent>*) override
			{
				if (!a_event || !nativeAlchemyOpen.load(std::memory_order_acquire) || !a_event->actor) {
					return RE::BSEventNotifyControl::kContinue;
				}
				auto* player = RE::PlayerCharacter::GetSingleton();
				if (!player || a_event->actor.get() != player) {
					return RE::BSEventNotifyControl::kContinue;
				}
				QueueRecalculation();
				return RE::BSEventNotifyControl::kContinue;
			}
		};

		MenuOpenCloseHandler handler;
		InventoryChangeHandler inventoryChangeHandler;
		EquipChangeHandler equipChangeHandler;
		InputHandler inputHandler;
		std::atomic_bool recalculationQueued = false;
		std::atomic_bool recalculationForceQueued = false;
		bool menuOpenCloseHandlerRegistered = false;
		bool inventoryChangeHandlerRegistered = false;
		bool equipChangeHandlerRegistered = false;
		bool inputHandlerRegistered = false;

		void QueueRecalculation(bool a_force)
		{
			if (devhub::ShouldSuppressInventoryRecalculation()) {
				if (autoMode.load() != AutoMode::Off) {
					StopAuto("Recalculation blocked by developer mode");
				}
				return;
			}
			if (a_force) {
				recalculationForceQueued.store(true, std::memory_order_release);
			}
			bool expected = false;
			if (!recalculationQueued.compare_exchange_strong(expected, true)) {
				return;
			}
			const auto generation = menuGeneration.load(std::memory_order_acquire);

			auto* taskInterface = SKSE::GetTaskInterface();
			if (!taskInterface) {
				recalculationQueued.store(false);
				recalculationForceQueued.store(false);
				if (autoMode.load() != AutoMode::Off) {
					StopAuto("SKSE task interface unavailable");
				}
				return;
			}
			taskInterface->AddTask([generation]() {
				recalculationQueued.store(false);
				const bool force = recalculationForceQueued.exchange(false, std::memory_order_acq_rel);
				const bool currentMenu = nativeAlchemyOpen.load(std::memory_order_acquire) && generation == menuGeneration.load(std::memory_order_acquire);
				if (!ui::IsVisible() || !currentMenu) {
					return;
				}
				const auto autoRecalcRound = autoRound.load();
				const auto autoRecalcSerial = autoRequestSerial.load();
				engine::RecalculateAsync([generation, force, autoRecalcRound, autoRecalcSerial]() {
					auto* task = SKSE::GetTaskInterface();
					if (!task) {
						return;
					}
					task->AddTask([generation, force, autoRecalcRound, autoRecalcSerial]() {
						const bool active = nativeAlchemyOpen.load(std::memory_order_acquire) && generation == menuGeneration.load(std::memory_order_acquire);
						if (!active) {
							return;
						}
						if (kDeveloper.GetValue() == 1) {
							confirmations::DrainPendingConfirmations(player);
						}
						RefreshAlchemyMenu();
						if (force && autoRecalcRound == autoRound.load() &&
							autoRecalcSerial == autoRequestSerial.load()) {
							AutoCraftStep();
						}
					});
				}, force);
			});
		}
	}

	void PumpAutoConfirmation()
	{
		if (!autoConfirming.load() || AutoNowMs() < autoNextVerificationMs.load()) {
			return;
		}
		bool expected = false;
		if (!autoVerificationQueued.compare_exchange_strong(expected, true)) {
			return;
		}
		autoNextVerificationMs.store(AutoNowMs() + kVerificationIntervalMs);
		const auto serial = autoRequestSerial.load();
		auto* task = SKSE::GetTaskInterface();
		if (!task) {
			autoVerificationQueued.store(false);
			StopAuto("SKSE verification task unavailable");
			return;
		}
		task->AddTask([serial]() {
			VerifyPendingAutoCraft(serial);
			autoVerificationQueued.store(false);
		});
	}

	AutoStatus GetAutoStatus()
	{
		return { autoPending.load() || autoMode.load() != AutoMode::Off,
			autoCrafted.load(), autoMessage.load(), autoLastKey.load() };
	}

	void RequestAutoAction(AutoAction action)
	{
		if (action == AutoAction::Stop) {
			StopAuto("Lilya: auto alchemy stopped");
			return;
		}
		if (!nativeAlchemyOpen.load() || !ui::IsVisible()) {
			SetAutoStatus("Alchemy menu not open");
			return;
		}
		if (AutoNowMs() < autoEarliestNewRequestMs.load()) {
			SetAutoStatus("Previous craft settling; wait three seconds");
			return;
		}
		if (autoMode.load() != AutoMode::Off || autoConfirming.load() || autoPending.exchange(true)) {
			SetAutoStatus("Already running; stop before another request");
			return;
		}
		const auto serial = autoRequestSerial.fetch_add(1) + 1;
		const auto generation = menuGeneration.load();
		auto* task = SKSE::GetTaskInterface();
		if (!task) {
			StopAuto("SKSE task interface unavailable");
			return;
		}
		SetAutoStatus("Command received; queued on game thread");
		task->AddTask([action, serial, generation]() {
			if (serial != autoRequestSerial.load()) {
				return;
			}
			if (generation != menuGeneration.load() || !nativeAlchemyOpen.load() || !ui::IsVisible()) {
				StopAuto("Alchemy menu changed before request");
				return;
			}
			const auto requested = action == AutoAction::Single ? AutoMode::Single :
				action == AutoAction::Select ? AutoMode::Select : AutoMode::Batch;
			pendingAutoCraft.reset();
			autoRound.fetch_add(1);
			autoCrafted.store(0);
			lastAutoRecipeGeneration.store(engine::GetRecipeCacheGeneration());
			autoMode.store(requested);
			autoPending.store(false);
			if (serial != autoRequestSerial.load()) {
				StopAuto("Request cancelled");
				return;
			}
			SetAutoStatus("Game thread started; recalculating recipes");
			QueueRecalculation(true);
		});
	}

	void Register()
	{
		if (!menuOpenCloseHandlerRegistered) {
			if (auto* uiInterface = RE::UI::GetSingleton()) {
				uiInterface->AddEventSink<RE::MenuOpenCloseEvent>(&handler);
				menuOpenCloseHandlerRegistered = true;
			}
		}
		if (!inventoryChangeHandlerRegistered) {
			if (auto* scriptEventSourceHolder = RE::ScriptEventSourceHolder::GetSingleton()) {
				if (auto* eventSource = scriptEventSourceHolder->GetEventSource<RE::TESContainerChangedEvent>()) {
					eventSource->AddEventSink(&inventoryChangeHandler);
					inventoryChangeHandlerRegistered = true;
				}
			}
		}
		if (!equipChangeHandlerRegistered) {
			if (auto* scriptEventSourceHolder = RE::ScriptEventSourceHolder::GetSingleton()) {
				if (auto* eventSource = scriptEventSourceHolder->GetEventSource<RE::TESEquipEvent>()) {
					eventSource->AddEventSink(&equipChangeHandler);
					equipChangeHandlerRegistered = true;
				}
			}
		}
		if (!inputHandlerRegistered) {
			if (auto* inputDeviceManager = RE::BSInputDeviceManager::GetSingleton()) {
				inputDeviceManager->PrependEventSink<RE::InputEvent*>(&inputHandler);
				inputHandlerRegistered = true;
			}
		}
	}

	void RequestRecalculation(bool a_force)
	{
		QueueRecalculation(a_force);
	}

	void RefreshAlchemyMenu(bool a_force)
	{
		if (!nativeAlchemyOpen.load(std::memory_order_acquire)) {
			return;
		}
		auto* uiInterface = RE::UI::GetSingleton();
		if (!uiInterface) {
			return;
		}
		auto craftingMenu = uiInterface->GetMenu<RE::CraftingMenu>();
		if (!craftingMenu) {
			return;
		}
		auto* submenu = craftingMenu->GetCraftingSubMenu();
		if (!IsAlchemySubMenu(submenu)) {
			return;
		}
		auto* alchemyMenu = static_cast<RE::CraftingSubMenus::CraftingSubMenus::AlchemyMenu*>(submenu);

		const bool hasPurity = player.hasPerkPurity;
		if (!a_force && alchemyMenu->playerHasPurityPerk == hasPurity) {
			return;
		}
		alchemyMenu->playerHasPurityPerk = hasPurity;
		alchemyMenu->UpdateCraftingInfo(RE::ActorValue::kAlchemy);
		alchemyMenu->playerHasPurityPerk = hasPurity;
	}

	bool GetCursorSnapshot(CursorSnapshot& a_snapshot)
	{
		CaptureNativeCursor();
		std::scoped_lock lock(nativeCursorMutex);
		if (!nativeCursorValid) {
			return false;
		}
		a_snapshot = nativeCursorSnapshot;
		return true;
	}

	std::vector<std::uint32_t> GetSelectedIngredientFormIDsInSelectionOrder()
	{
		std::vector<std::uint32_t> selectedFormIDs;
		if (!nativeAlchemyOpen.load(std::memory_order_acquire)) {
			return selectedFormIDs;
		}

		auto* uiInterface = RE::UI::GetSingleton();
		if (!uiInterface) {
			return selectedFormIDs;
		}
		auto craftingMenu = uiInterface->GetMenu<RE::CraftingMenu>();
		if (!craftingMenu) {
			return selectedFormIDs;
		}
		auto* submenu = craftingMenu->GetCraftingSubMenu();
		if (!IsAlchemySubMenu(submenu)) {
			return selectedFormIDs;
		}

		auto* alchemyMenu = static_cast<RE::CraftingSubMenus::CraftingSubMenus::AlchemyMenu*>(submenu);
		for (const auto selectedIndex : alchemyMenu->selectedIndexes) {
			if (selectedIndex >= alchemyMenu->ingredientEntries.size()) {
				continue;
			}
			const auto& entry = alchemyMenu->ingredientEntries[selectedIndex];
			if (!entry.ingredient || !entry.ingredient->object) {
				continue;
			}
			selectedFormIDs.push_back(entry.ingredient->object->GetFormID());
		}

		return selectedFormIDs;
	}

	std::vector<std::uint32_t> GetSelectedIngredientFormIDs()
	{
		auto selectedFormIDs = GetSelectedIngredientFormIDsInSelectionOrder();
		std::sort(selectedFormIDs.begin(), selectedFormIDs.end());
		selectedFormIDs.erase(std::unique(selectedFormIDs.begin(), selectedFormIDs.end()), selectedFormIDs.end());
		return selectedFormIDs;
	}
}
