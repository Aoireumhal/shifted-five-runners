module
public import Shifted.Four.Atlas
public meta import Shifted.Four.Atlas
@[expose] public section
namespace Shifted.Four.Atlas.P67
def rows : List ℕ := [33157,34461,34833,49669,49673,49674,49686,50314,52895,66182,66185,66314,82699,82704,82715,82957,99208,99213,99231,132628,134814,148759]
theorem checked : blockOK 67 rows=true := by native_decide
end Shifted.Four.Atlas.P67
