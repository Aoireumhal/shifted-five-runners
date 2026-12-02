module
public import Shifted.InstanceData
public meta import Shifted.InstanceData
@[expose] public section
namespace Shifted.Scan.Instance
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem checked : checkAll=true := by native_decide

end Shifted.Scan.Instance
