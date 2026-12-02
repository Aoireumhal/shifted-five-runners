module
public import Shifted.BinaryData
@[expose] public section
namespace Shifted.Chart.Binary.B106
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked : (List.range 256).all (fun j => valid (decode (27136+j)) (proposed (27136+j)))=true := by decide
end Shifted.Chart.Binary.B106
