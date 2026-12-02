module
public import Shifted.PhaseCover.Four.V1_2_3_4
public import Shifted.PhaseCover.Four.V1_3_4_6
public import Shifted.PhaseCover.Four.V1_3_4_7
public import Shifted.PhaseCover.Four.V2_3_5_7
@[expose] public section
namespace Shifted.PhaseCover.Four
def examples : List (Fin 4 → ℕ) := [Shifted.PhaseCover.Four.V1_2_3_4.speeds,Shifted.PhaseCover.Four.V1_3_4_6.speeds,Shifted.PhaseCover.Four.V1_3_4_7.speeds,Shifted.PhaseCover.Four.V2_3_5_7.speeds]
theorem every_example {v : Fin 4 → ℕ} (h : v∈examples) : ∀ s : Fin 4 → ℝ,∃ t : ℝ,∀ i,Safe (1/5) (s i+(v i:ℝ)*t) := by
  simp only [examples,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact Shifted.PhaseCover.Four.V1_2_3_4.good
  · exact Shifted.PhaseCover.Four.V1_3_4_6.good
  · exact Shifted.PhaseCover.Four.V1_3_4_7.good
  · exact Shifted.PhaseCover.Four.V2_3_5_7.good
end Shifted.PhaseCover.Four
