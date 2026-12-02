module
public import Shifted.LVP.G41.B000

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Shifted.LVP.G41
open Shapes
/-- Independent ordinary-kernel evaluation of the four-parallel case. -/
theorem root_kernel : Impossible C41 root41 := by
  have h : checkNodes C41 catalog #[] batch0=true := by decide
  exact (known_append catalog_good (known_empty _) h) 0 root41 (by decide)
end Shifted.LVP.G41
