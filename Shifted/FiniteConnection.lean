module
public import Shifted.Frames
public import Shifted.Registry

@[expose] public section
namespace Shifted.Scan
open scoped BigOperators

/-- A successful complete integer scan leaves only the registered cases.
Every registered row has a certified real-phase proof or is the canonical exception. -/
theorem bounded_from_scan (four : FourSpeed) (frames : List Fast.Frame)
    (all : ∀ f∈frames, FrameSound f)
    (checked : through 1 537 (fun a => stratum 2699 a (Fast.dGate frames) (Fast.eGate frames) Registry.accept)=true)
    {v : Fin 5 → ℕ} (mono : StrictMono v) (pos : ∀i,0<v i) (prim : Primitive v) (bad : ¬Good v)
    (height : (∑ i,v i)<2700) : v=canonical := by
  have h : v 0+(v 1+(v 2+(v 3+v 4)))<2700 := by simpa [Fin.sum_univ_succ] using height
  have sum : v 0+v 1+v 2+v 3+v 4≤2699 := by omega
  have ab := mono (show (0:Fin 5)<1 by decide)
  have bc := mono (show (1:Fin 5)<2 by decide)
  have cd := mono (show (2:Fin 5)<3 by decide)
  have de := mono (show (3:Fin 5)<4 by decide)
  have bounded (i : Fin 5) : v i<2700 := (mono.monotone (show i≤4 from Fin.le_last _)).trans_lt (by omega)
  have blocks := gates_sound frames all v mono pos prim bad bounded
  have str := through_sound checked (show 1≤v 0 by have := pos 0;omega) (by omega : v 0≤537)
  have accepted := stratum_sound str ab bc cd de sum blocks.1 blocks.2
  exact (Registry.sound four mono pos prim (fun i => (bounded i).trans_le (by decide)) accepted).resolve_right bad

end Shifted.Scan
