module
public import Shifted.LVP.G11111.B003
public meta import Shifted.LVP.G11111.B003

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G11111
open Shapes
def batch4 : List Node := decodeNodes (include_str "B004.data")
theorem checked4 : checkNodes C11111 catalog arr3 batch4=true := by native_decide
def arr4 := appendNodes arr3 batch4
theorem known4 : Known C11111 arr4 := known_append catalog_good known3 checked4
end Shifted.LVP.G11111
