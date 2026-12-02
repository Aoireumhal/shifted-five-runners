module
public import Shifted.Four.Atlas
public meta import Shifted.Four.Atlas
@[expose] public section
namespace Shifted.Four.Atlas.P103
def rows : List ℕ := [115727]
theorem checked : blockOK 103 rows=true := by native_decide
end Shifted.Four.Atlas.P103
