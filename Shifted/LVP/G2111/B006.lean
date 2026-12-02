module
public import Shifted.LVP.G2111.B005
public meta import Shifted.LVP.G2111.B005

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G2111
open Shapes
def batch6 : List Node := decodeNodes (include_str "B006.data")
theorem checked6 : checkNodes C2111 catalog arr5 batch6=true := by native_decide
def arr6 := appendNodes arr5 batch6
theorem known6 : Known C2111 arr6 := known_append catalog_good known5 checked6
theorem root_excluded : Impossible C2111 root2111 := by
  apply known6 9418
  native_decide
end Shifted.LVP.G2111
