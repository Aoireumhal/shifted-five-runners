module
public import Shifted.LVP.G11111.B002
public meta import Shifted.LVP.G11111.B002

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G11111
open Shapes
def batch3 : List Node := decodeNodes (include_str "B003.data")
theorem checked3 : checkNodes C11111 catalog arr2 batch3=true := by native_decide
def arr3 := appendNodes arr2 batch3
theorem known3 : Known C11111 arr3 := known_append catalog_good known2 checked3
end Shifted.LVP.G11111
