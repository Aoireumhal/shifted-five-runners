module
public import Shifted.Tables.P73
public import Shifted.PrimeAtlas.P73
public meta import Shifted.Tables.P73
public meta import Shifted.PrimeAtlas.P73
@[expose] public section
namespace Shifted.PrimeCheck.P73
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem verified : Scan.verifies 73 Tables.P73.rows (Shape.table 73 PrimeAtlas.P73.blocks)=true := by native_decide
end Shifted.PrimeCheck.P73
