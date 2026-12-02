module
public import Shifted.LVP.G11111.B017
public meta import Shifted.LVP.G11111.B017

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G11111
open Shapes
def batch18 : List Node := decodeNodes (include_str "B018.data")
theorem checked18 : checkNodes C11111 catalog arr17 batch18=true := by native_decide
def arr18 := appendNodes arr17 batch18
theorem known18 : Known C11111 arr18 := known_append catalog_good known17 checked18
end Shifted.LVP.G11111
