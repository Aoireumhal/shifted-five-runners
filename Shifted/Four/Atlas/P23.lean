module
public import Shifted.Four.Atlas
public meta import Shifted.Four.Atlas
@[expose] public section
namespace Shifted.Four.Atlas.P23
def rows : List ℕ := [33287,33288,33289,33290,33546,66183]
theorem checked : blockOK 23 rows=true := by native_decide
end Shifted.Four.Atlas.P23
