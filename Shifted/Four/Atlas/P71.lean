module
public import Shifted.Four.Atlas
public meta import Shifted.Four.Atlas
@[expose] public section
namespace Shifted.Four.Atlas.P71
def rows : List ℕ := [33157,49673,66185,82695,247839,264353]
theorem checked : blockOK 71 rows=true := by native_decide
end Shifted.Four.Atlas.P71
