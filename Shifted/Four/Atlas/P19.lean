module
public import Shifted.Four.Atlas
public meta import Shifted.Four.Atlas
@[expose] public section
namespace Shifted.Four.Atlas.P19
def rows : List ℕ := [33288]
theorem checked : blockOK 19 rows=true := by native_decide
end Shifted.Four.Atlas.P19
