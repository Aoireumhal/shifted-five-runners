module
public import Shifted.LVP.G221.B000
public meta import Shifted.LVP.G221.B000

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G221
open Shapes
def batch1 : List Node := decodeNodes (include_str "B001.data")
theorem checked1 : checkNodes C221 catalog arr0 batch1=true := by native_decide
def arr1 := appendNodes arr0 batch1
theorem known1 : Known C221 arr1 := known_append catalog_good known0 checked1
theorem root_excluded : Impossible C221 root221 := by
  apply known1 2392
  native_decide
end Shifted.LVP.G221
