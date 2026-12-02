module
public import Shifted.LVP.G11111.B010
public meta import Shifted.LVP.G11111.B010

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G11111
open Shapes
def batch11 : List Node := decodeNodes (include_str "B011.data")
theorem checked11 : checkNodes C11111 catalog arr10 batch11=true := by native_decide
def arr11 := appendNodes arr10 batch11
theorem known11 : Known C11111 arr11 := known_append catalog_good known10 checked11
end Shifted.LVP.G11111
