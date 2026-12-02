module
public import Shifted.Tables.P59
public import Shifted.PrimeAtlas.P59
public meta import Shifted.Tables.P59
public meta import Shifted.PrimeAtlas.P59
@[expose] public section
namespace Shifted.PrimeCheck.P59
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem verified : Scan.verifies 59 Tables.P59.rows (Shape.table 59 PrimeAtlas.P59.blocks)=true := by native_decide
end Shifted.PrimeCheck.P59
