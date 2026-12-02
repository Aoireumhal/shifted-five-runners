module
public import Shifted.LVP.G11111.B015
public meta import Shifted.LVP.G11111.B015

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G11111
open Shapes
def batch16 : List Node := decodeNodes (include_str "B016.data")
theorem checked16 : checkNodes C11111 catalog arr15 batch16=true := by native_decide
def arr16 := appendNodes arr15 batch16
theorem known16 : Known C11111 arr16 := known_append catalog_good known15 checked16
end Shifted.LVP.G11111
