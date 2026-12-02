module
public import Shifted.LVP.Certificate

@[expose] public section
namespace Shifted.LVP.Terminals
def B78 : List (System × Certificate) := [
  (⟨[[((1,0,0),1),((0,0,0),-1)],[((0,1,0),1),((0,0,0),-1)],[((0,0,0),1)],[((0,1,0),1)],[((1,0,0),-1),((0,1,0),1)],[((1,0,0),1)],[((1,0,0),1)],[((0,1,0),1)],[((0,0,0),1)],[((0,1,0),1),((0,0,0),-1)]],[[],[],[((1,1,0),1),((1,0,0),-1)],[((0,2,0),1),((0,0,0),-1)],[((1,1,0),1),((1,0,0),-1)]]⟩,.positive [(2,[((0,0,0),1)])] [(0,[0,1]),(0,[1])])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem B78_checked : B78.all (fun r => check r.1 r.2)=true := by decide
end Shifted.LVP.Terminals
