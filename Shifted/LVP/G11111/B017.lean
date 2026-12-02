module
public import Shifted.LVP.G11111.B016
public meta import Shifted.LVP.G11111.B016

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G11111
open Shapes
def batch17 : List Node := decodeNodes (include_str "B017.data")
theorem checked17 : checkNodes C11111 catalog arr16 batch17=true := by native_decide
def arr17 := appendNodes arr16 batch17
theorem known17 : Known C11111 arr17 := known_append catalog_good known16 checked17
end Shifted.LVP.G11111
