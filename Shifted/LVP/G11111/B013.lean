module
public import Shifted.LVP.G11111.B012
public meta import Shifted.LVP.G11111.B012

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G11111
open Shapes
def batch13 : List Node := decodeNodes (include_str "B013.data")
theorem checked13 : checkNodes C11111 catalog arr12 batch13=true := by native_decide
def arr13 := appendNodes arr12 batch13
theorem known13 : Known C11111 arr13 := known_append catalog_good known12 checked13
end Shifted.LVP.G11111
