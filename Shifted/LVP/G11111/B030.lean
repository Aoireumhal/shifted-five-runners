module
public import Shifted.LVP.G11111.B029
public meta import Shifted.LVP.G11111.B029

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G11111
open Shapes
def batch30 : List Node := decodeNodes (include_str "B030.data")
theorem checked30 : checkNodes C11111 catalog arr29 batch30=true := by native_decide
def arr30 := appendNodes arr29 batch30
theorem known30 : Known C11111 arr30 := known_append catalog_good known29 checked30
theorem root_excluded : Impossible C11111 root11111 := by
  apply known30 77474
  native_decide
end Shifted.LVP.G11111
