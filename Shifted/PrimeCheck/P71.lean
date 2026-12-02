module
public import Shifted.Tables.P71
public import Shifted.PrimeAtlas.P71
public meta import Shifted.Tables.P71
public meta import Shifted.PrimeAtlas.P71
@[expose] public section
namespace Shifted.PrimeCheck.P71
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem verified : Scan.verifies 71 Tables.P71.rows (Shape.table 71 PrimeAtlas.P71.blocks)=true := by native_decide
end Shifted.PrimeCheck.P71
