module
public import Shifted.BinaryData
@[expose] public section
namespace Shifted.Chart.Binary.B124
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked : (List.range 256).all (fun j => valid (decode (31744+j)) (proposed (31744+j)))=true := by decide
end Shifted.Chart.Binary.B124
