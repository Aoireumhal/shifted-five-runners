module
public import Shifted.LVP.Shapes
public import Shifted.LVP.Decode
public meta import Shifted.LVP.Shapes
public meta import Shifted.LVP.Decode

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G32
open Shapes
def batch0 : List Node := decodeNodes (include_str "B000.data")
theorem checked0 : checkNodes C32 catalog #[] batch0=true := by native_decide
def arr0 := appendNodes #[] batch0
theorem known0 : Known C32 arr0 := known_append catalog_good (known_empty _) checked0
theorem root_excluded : Impossible C32 root32 := by
  apply known0 30
  native_decide
end Shifted.LVP.G32
