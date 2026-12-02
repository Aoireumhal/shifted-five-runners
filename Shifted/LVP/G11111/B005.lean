module
public import Shifted.LVP.G11111.B004
public meta import Shifted.LVP.G11111.B004

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G11111
open Shapes
def batch5 : List Node := decodeNodes (include_str "B005.data")
theorem checked5 : checkNodes C11111 catalog arr4 batch5=true := by native_decide
def arr5 := appendNodes arr4 batch5
theorem known5 : Known C11111 arr5 := known_append catalog_good known4 checked5
end Shifted.LVP.G11111
