module
public import Shifted.Four.Atlas
public meta import Shifted.Four.Atlas
@[expose] public section
namespace Shifted.Four.Atlas.P79
def rows : List ℕ := [66182,66185,70310,82699,99208,99213,115721,115727,132241,231325,297381]
theorem checked : blockOK 79 rows=true := by native_decide
end Shifted.Four.Atlas.P79
