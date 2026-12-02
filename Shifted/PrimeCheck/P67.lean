module
public import Shifted.Tables.P67
public import Shifted.PrimeAtlas.P67
public meta import Shifted.Tables.P67
public meta import Shifted.PrimeAtlas.P67
@[expose] public section
namespace Shifted.PrimeCheck.P67
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem verified : Scan.verifies 67 Tables.P67.rows (Shape.table 67 PrimeAtlas.P67.blocks)=true := by native_decide
end Shifted.PrimeCheck.P67
