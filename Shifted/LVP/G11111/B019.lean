module
public import Shifted.LVP.G11111.B018
public meta import Shifted.LVP.G11111.B018

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G11111
open Shapes
def batch19 : List Node := decodeNodes (include_str "B019.data")
theorem checked19 : checkNodes C11111 catalog arr18 batch19=true := by native_decide
def arr19 := appendNodes arr18 batch19
theorem known19 : Known C11111 arr19 := known_append catalog_good known18 checked19
end Shifted.LVP.G11111
