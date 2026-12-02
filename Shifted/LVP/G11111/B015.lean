module
public import Shifted.LVP.G11111.B014
public meta import Shifted.LVP.G11111.B014

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G11111
open Shapes
def batch15 : List Node := decodeNodes (include_str "B015.data")
theorem checked15 : checkNodes C11111 catalog arr14 batch15=true := by native_decide
def arr15 := appendNodes arr14 batch15
theorem known15 : Known C11111 arr15 := known_append catalog_good known14 checked15
end Shifted.LVP.G11111
