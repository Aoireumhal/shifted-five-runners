module
public import Shifted.PhaseCover.Decode
public meta import Shifted.PhaseCover.Decode
@[expose] public section
namespace Shifted.PhaseCover.Four.V1_3_4_7
def speeds : Fin 4 → ℕ := ![1,3,4,7]
def proofTree : Tree := readTree 4 (include_str "V1_3_4_7.data")
theorem checked : validate speeds (box 3) proofTree=true := by native_decide
theorem good : ∀ s : Fin 4 → ℝ,∃ t : ℝ,∀ i,Safe (1/5) (s i+(speeds i:ℝ)*t) := by
  have h := all_phases (d:=3) (v:=speeds) (by decide) proofTree checked
  norm_num at h ⊢
  exact h
end Shifted.PhaseCover.Four.V1_3_4_7
