module
public import Shifted.Four.Atlas
public meta import Shifted.Four.Atlas
@[expose] public section
namespace Shifted.Four.Atlas.P83
def rows : List ℕ := [66185,70568,82695,99208,103207,132241,148755]
theorem checked : blockOK 83 rows=true := by native_decide
end Shifted.Four.Atlas.P83
