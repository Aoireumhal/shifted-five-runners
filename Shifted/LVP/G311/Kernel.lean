module
public import Shifted.LVP.G311.B000

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Shifted.LVP.G311
open Shapes
/-- Independent ordinary-kernel evaluation of the three-parallel plus two distinct directions case. -/
theorem root_kernel : Impossible C311 root311 := by
  have h : checkNodes C311 catalog #[] batch0=true := by decide
  exact (known_append catalog_good (known_empty _) h) 17 root311 (by decide)
end Shifted.LVP.G311
