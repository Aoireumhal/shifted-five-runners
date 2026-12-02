module
public import Shifted.BinaryData
@[expose] public section
namespace Shifted.Chart.Binary.B115
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked : (List.range 256).all (fun j => valid (decode (29440+j)) (proposed (29440+j)))=true := by decide
end Shifted.Chart.Binary.B115
