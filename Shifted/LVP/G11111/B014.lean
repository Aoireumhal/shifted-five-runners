module
public import Shifted.LVP.G11111.B013
public meta import Shifted.LVP.G11111.B013

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G11111
open Shapes
def batch14 : List Node := decodeNodes (include_str "B014.data")
theorem checked14 : checkNodes C11111 catalog arr13 batch14=true := by native_decide
def arr14 := appendNodes arr13 batch14
theorem known14 : Known C11111 arr14 := known_append catalog_good known13 checked14
end Shifted.LVP.G11111
