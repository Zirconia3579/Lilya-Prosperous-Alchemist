#pragma once

#include <cstdint>
#include <vector>

namespace alchemist::menu {
	struct CursorSnapshot {
		float x = -1.0f;
		float y = -1.0f;
		float width = 0.0f;
		float height = 0.0f;
	};

	// UI and keyboard share the same explicit, cancellable requests.
	enum class AutoAction { Select, Single, Batch, Stop };
	struct AutoStatus {
		bool active;
		int crafted;
		const char* message;
		unsigned int lastKey;
	};
	void RequestAutoAction(AutoAction action);
	AutoStatus GetAutoStatus();
	void PumpAutoConfirmation();

	void Register();
	void RequestRecalculation(bool a_force = false);
	void RefreshAlchemyMenu(bool a_force = false);
	bool GetCursorSnapshot(CursorSnapshot& a_snapshot);
	std::vector<std::uint32_t> GetSelectedIngredientFormIDsInSelectionOrder();
	std::vector<std::uint32_t> GetSelectedIngredientFormIDs();
}
