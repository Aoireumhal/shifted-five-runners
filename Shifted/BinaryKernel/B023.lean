module
public import Shifted.BinaryData
@[expose] public section
namespace Shifted.Chart.Binary.B023
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked : (List.range 256).all (fun j => valid (decode (5888+j)) (proposed (5888+j)))=true := by decide
end Shifted.Chart.Binary.B023
