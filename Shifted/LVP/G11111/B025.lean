module
public import Shifted.LVP.G11111.B024
public meta import Shifted.LVP.G11111.B024

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G11111
open Shapes
def batch25 : List Node := decodeNodes (include_str "B025.data")
theorem checked25 : checkNodes C11111 catalog arr24 batch25=true := by native_decide
def arr25 := appendNodes arr24 batch25
theorem known25 : Known C11111 arr25 := known_append catalog_good known24 checked25
end Shifted.LVP.G11111
