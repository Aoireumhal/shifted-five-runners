module
public import Shifted.LVP.G11111.B011
public meta import Shifted.LVP.G11111.B011

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G11111
open Shapes
def batch12 : List Node := decodeNodes (include_str "B012.data")
theorem checked12 : checkNodes C11111 catalog arr11 batch12=true := by native_decide
def arr12 := appendNodes arr11 batch12
theorem known12 : Known C11111 arr12 := known_append catalog_good known11 checked12
end Shifted.LVP.G11111
