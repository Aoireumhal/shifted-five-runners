module
public import Shifted.LVP.G11111.B020
public meta import Shifted.LVP.G11111.B020

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G11111
open Shapes
def batch21 : List Node := decodeNodes (include_str "B021.data")
theorem checked21 : checkNodes C11111 catalog arr20 batch21=true := by native_decide
def arr21 := appendNodes arr20 batch21
theorem known21 : Known C11111 arr21 := known_append catalog_good known20 checked21
end Shifted.LVP.G11111
