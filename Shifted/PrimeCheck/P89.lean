module
public import Shifted.Tables.P89
public import Shifted.PrimeAtlas.P89
public meta import Shifted.Tables.P89
public meta import Shifted.PrimeAtlas.P89
@[expose] public section
namespace Shifted.PrimeCheck.P89
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem verified : Scan.verifies 89 Tables.P89.rows (Shape.table 89 PrimeAtlas.P89.blocks)=true := by native_decide
end Shifted.PrimeCheck.P89
