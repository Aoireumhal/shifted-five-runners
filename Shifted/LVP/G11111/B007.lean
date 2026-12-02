module
public import Shifted.LVP.G11111.B006
public meta import Shifted.LVP.G11111.B006

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G11111
open Shapes
def batch7 : List Node := decodeNodes (include_str "B007.data")
theorem checked7 : checkNodes C11111 catalog arr6 batch7=true := by native_decide
def arr7 := appendNodes arr6 batch7
theorem known7 : Known C11111 arr7 := known_append catalog_good known6 checked7
end Shifted.LVP.G11111
