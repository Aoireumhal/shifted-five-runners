module
public import Shifted.LVP.G11111.B025
public meta import Shifted.LVP.G11111.B025

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G11111
open Shapes
def batch26 : List Node := decodeNodes (include_str "B026.data")
theorem checked26 : checkNodes C11111 catalog arr25 batch26=true := by native_decide
def arr26 := appendNodes arr25 batch26
theorem known26 : Known C11111 arr26 := known_append catalog_good known25 checked26
end Shifted.LVP.G11111
