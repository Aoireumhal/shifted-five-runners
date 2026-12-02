module
public import Shifted.LVP.G11111.B023
public meta import Shifted.LVP.G11111.B023

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G11111
open Shapes
def batch24 : List Node := decodeNodes (include_str "B024.data")
theorem checked24 : checkNodes C11111 catalog arr23 batch24=true := by native_decide
def arr24 := appendNodes arr23 batch24
theorem known24 : Known C11111 arr24 := known_append catalog_good known23 checked24
end Shifted.LVP.G11111
