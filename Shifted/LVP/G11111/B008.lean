module
public import Shifted.LVP.G11111.B007
public meta import Shifted.LVP.G11111.B007

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G11111
open Shapes
def batch8 : List Node := decodeNodes (include_str "B008.data")
theorem checked8 : checkNodes C11111 catalog arr7 batch8=true := by native_decide
def arr8 := appendNodes arr7 batch8
theorem known8 : Known C11111 arr8 := known_append catalog_good known7 checked8
end Shifted.LVP.G11111
