module
public import Shifted.LVP.G11111.B009
public meta import Shifted.LVP.G11111.B009

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G11111
open Shapes
def batch10 : List Node := decodeNodes (include_str "B010.data")
theorem checked10 : checkNodes C11111 catalog arr9 batch10=true := by native_decide
def arr10 := appendNodes arr9 batch10
theorem known10 : Known C11111 arr10 := known_append catalog_good known9 checked10
end Shifted.LVP.G11111
