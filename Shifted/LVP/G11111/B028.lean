module
public import Shifted.LVP.G11111.B027
public meta import Shifted.LVP.G11111.B027

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G11111
open Shapes
def batch28 : List Node := decodeNodes (include_str "B028.data")
theorem checked28 : checkNodes C11111 catalog arr27 batch28=true := by native_decide
def arr28 := appendNodes arr27 batch28
theorem known28 : Known C11111 arr28 := known_append catalog_good known27 checked28
end Shifted.LVP.G11111
