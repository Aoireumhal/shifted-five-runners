module
public import Shifted.LVP.G11111.B021
public meta import Shifted.LVP.G11111.B021

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G11111
open Shapes
def batch22 : List Node := decodeNodes (include_str "B022.data")
theorem checked22 : checkNodes C11111 catalog arr21 batch22=true := by native_decide
def arr22 := appendNodes arr21 batch22
theorem known22 : Known C11111 arr22 := known_append catalog_good known21 checked22
end Shifted.LVP.G11111
