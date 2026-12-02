module
public import Shifted.Four.Atlas
public meta import Shifted.Four.Atlas
@[expose] public section
namespace Shifted.Four.Atlas.P89
def rows : List ℕ := [33157,49669,66182,66185,70955,82699,99213,198286,214811,332067]
theorem checked : blockOK 89 rows=true := by native_decide
end Shifted.Four.Atlas.P89
