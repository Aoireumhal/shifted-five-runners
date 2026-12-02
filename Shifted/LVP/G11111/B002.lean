module
public import Shifted.LVP.G11111.B001
public meta import Shifted.LVP.G11111.B001

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G11111
open Shapes
def batch2 : List Node := decodeNodes (include_str "B002.data")
theorem checked2 : checkNodes C11111 catalog arr1 batch2=true := by native_decide
def arr2 := appendNodes arr1 batch2
theorem known2 : Known C11111 arr2 := known_append catalog_good known1 checked2
end Shifted.LVP.G11111
