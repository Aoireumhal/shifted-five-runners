module
public import Shifted.Tables.P47
public import Shifted.PrimeAtlas.P47
public meta import Shifted.Tables.P47
public meta import Shifted.PrimeAtlas.P47
@[expose] public section
namespace Shifted.PrimeCheck.P47
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem verified : Scan.verifies 47 Tables.P47.rows (Shape.table 47 PrimeAtlas.P47.blocks)=true := by native_decide
end Shifted.PrimeCheck.P47
