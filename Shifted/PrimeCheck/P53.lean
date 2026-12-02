module
public import Shifted.Tables.P53
public import Shifted.PrimeAtlas.P53
public meta import Shifted.Tables.P53
public meta import Shifted.PrimeAtlas.P53
@[expose] public section
namespace Shifted.PrimeCheck.P53
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem verified : Scan.verifies 53 Tables.P53.rows (Shape.table 53 PrimeAtlas.P53.blocks)=true := by native_decide
end Shifted.PrimeCheck.P53
