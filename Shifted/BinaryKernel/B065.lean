module
public import Shifted.BinaryData
@[expose] public section
namespace Shifted.Chart.Binary.B065
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked : (List.range 256).all (fun j => valid (decode (16640+j)) (proposed (16640+j)))=true := by decide
end Shifted.Chart.Binary.B065
