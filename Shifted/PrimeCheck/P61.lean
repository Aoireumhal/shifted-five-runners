module
public import Shifted.Tables.P61
public import Shifted.PrimeAtlas.P61
public meta import Shifted.Tables.P61
public meta import Shifted.PrimeAtlas.P61
@[expose] public section
namespace Shifted.PrimeCheck.P61
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem verified : Scan.verifies 61 Tables.P61.rows (Shape.table 61 PrimeAtlas.P61.blocks)=true := by native_decide
end Shifted.PrimeCheck.P61
