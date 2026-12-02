module
public import Shifted.Tables.P79
public import Shifted.PrimeAtlas.P79
public meta import Shifted.Tables.P79
public meta import Shifted.PrimeAtlas.P79
@[expose] public section
namespace Shifted.PrimeCheck.P79
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem verified : Scan.verifies 79 Tables.P79.rows (Shape.table 79 PrimeAtlas.P79.blocks)=true := by native_decide
end Shifted.PrimeCheck.P79
