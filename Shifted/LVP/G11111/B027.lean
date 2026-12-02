module
public import Shifted.LVP.G11111.B026
public meta import Shifted.LVP.G11111.B026

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G11111
open Shapes
def batch27 : List Node := decodeNodes (include_str "B027.data")
theorem checked27 : checkNodes C11111 catalog arr26 batch27=true := by native_decide
def arr27 := appendNodes arr26 batch27
theorem known27 : Known C11111 arr27 := known_append catalog_good known26 checked27
end Shifted.LVP.G11111
