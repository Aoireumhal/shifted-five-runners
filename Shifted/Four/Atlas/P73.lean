module
public import Shifted.Four.Atlas
public meta import Shifted.Four.Atlas
@[expose] public section
namespace Shifted.Four.Atlas.P73
def rows : List ℕ := [53410,66185,69923,82695,115727,214811,247839]
theorem checked : blockOK 73 rows=true := by native_decide
end Shifted.Four.Atlas.P73
