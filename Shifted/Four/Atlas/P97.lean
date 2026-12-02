module
public import Shifted.Four.Atlas
public meta import Shifted.Four.Atlas
@[expose] public section
namespace Shifted.Four.Atlas.P97
def rows : List ℕ := [66182,82699,99208,99213,104110,132234,136749,280867,330390,330409]
theorem checked : blockOK 97 rows=true := by native_decide
end Shifted.Four.Atlas.P97
