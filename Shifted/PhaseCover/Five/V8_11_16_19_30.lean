module
public import Shifted.PhaseCover.Decode
public meta import Shifted.PhaseCover.Decode
@[expose] public section
namespace Shifted.PhaseCover.Five.V8_11_16_19_30
def speeds : Fin 5 → ℕ := ![8,11,16,19,30]
def proofTree : Tree := readTree 5 (include_str "V8_11_16_19_30.data")
theorem checked : validate speeds (box 4) proofTree=true := by native_decide
theorem good : ∀ s : Fin 5 → ℝ,∃ t : ℝ,∀ i,Safe (1/6) (s i+(speeds i:ℝ)*t) := by
  have h := all_phases (d:=4) (v:=speeds) (by decide) proofTree checked
  norm_num at h ⊢
  exact h
end Shifted.PhaseCover.Five.V8_11_16_19_30
