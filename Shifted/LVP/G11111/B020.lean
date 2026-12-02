module
public import Shifted.LVP.G11111.B019
public meta import Shifted.LVP.G11111.B019

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G11111
open Shapes
def batch20 : List Node := decodeNodes (include_str "B020.data")
theorem checked20 : checkNodes C11111 catalog arr19 batch20=true := by native_decide
def arr20 := appendNodes arr19 batch20
theorem known20 : Known C11111 arr20 := known_append catalog_good known19 checked20
end Shifted.LVP.G11111
