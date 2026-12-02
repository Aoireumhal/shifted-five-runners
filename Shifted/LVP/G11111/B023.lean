module
public import Shifted.LVP.G11111.B022
public meta import Shifted.LVP.G11111.B022

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G11111
open Shapes
def batch23 : List Node := decodeNodes (include_str "B023.data")
theorem checked23 : checkNodes C11111 catalog arr22 batch23=true := by native_decide
def arr23 := appendNodes arr22 batch23
theorem known23 : Known C11111 arr23 := known_append catalog_good known22 checked23
end Shifted.LVP.G11111
