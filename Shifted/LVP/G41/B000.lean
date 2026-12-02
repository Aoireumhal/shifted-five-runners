module
public import Shifted.LVP.Shapes
public import Shifted.LVP.Decode
public meta import Shifted.LVP.Shapes
public meta import Shifted.LVP.Decode

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shifted.LVP.G41
open Shapes
def batch0 : List Node := [
  ([[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,0,1]],.branch 4 [.sign,.cut 8 (.linear 7),.sign,.sign,.cut 6 (.linear 4),.cut 6 (.linear 5),.sign,.sign,.sign,.cut 3 (.linear 0),.cut 3 (.linear 1),.cut 3 (.linear 2),.sign,.sign,.sign,.sign])]
theorem checked0 : checkNodes C41 catalog #[] batch0=true := by native_decide
def arr0 := appendNodes #[] batch0
theorem known0 : Known C41 arr0 := known_append catalog_good (known_empty _) checked0
theorem root_excluded : Impossible C41 root41 := by
  apply known0 0
  native_decide
end Shifted.LVP.G41
