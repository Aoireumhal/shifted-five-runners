module
public import Shifted.BinaryData
@[expose] public section
namespace Shifted.Chart.Binary.B016
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked : (List.range 256).all (fun j => valid (decode (4096+j)) (proposed (4096+j)))=true := by decide
end Shifted.Chart.Binary.B016
