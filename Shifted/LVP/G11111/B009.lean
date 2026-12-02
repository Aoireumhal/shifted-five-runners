module
public import Shifted.LVP.G11111.B008
public meta import Shifted.LVP.G11111.B008

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G11111
open Shapes
def batch9 : List Node := decodeNodes (include_str "B009.data")
theorem checked9 : checkNodes C11111 catalog arr8 batch9=true := by native_decide
def arr9 := appendNodes arr8 batch9
theorem known9 : Known C11111 arr9 := known_append catalog_good known8 checked9
end Shifted.LVP.G11111
