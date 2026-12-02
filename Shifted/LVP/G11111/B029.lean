module
public import Shifted.LVP.G11111.B028
public meta import Shifted.LVP.G11111.B028

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G11111
open Shapes
def batch29 : List Node := decodeNodes (include_str "B029.data")
theorem checked29 : checkNodes C11111 catalog arr28 batch29=true := by native_decide
def arr29 := appendNodes arr28 batch29
theorem known29 : Known C11111 arr29 := known_append catalog_good known28 checked29
end Shifted.LVP.G11111
