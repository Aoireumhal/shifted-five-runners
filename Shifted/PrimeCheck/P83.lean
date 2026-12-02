module
public import Shifted.Tables.P83
public import Shifted.PrimeAtlas.P83
public meta import Shifted.Tables.P83
public meta import Shifted.PrimeAtlas.P83
@[expose] public section
namespace Shifted.PrimeCheck.P83
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem verified : Scan.verifies 83 Tables.P83.rows (Shape.table 83 PrimeAtlas.P83.blocks)=true := by native_decide
end Shifted.PrimeCheck.P83
