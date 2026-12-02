module
public import Shifted.Four.Minima

@[expose] public section
namespace Shifted.Four
noncomputable section
open Set Submodule Module MeasureTheory
open scoped BigOperators Pointwise

/-- Safe radius guaranteed on an orbit with specified integral directions. -/
def Clearance {n : ℕ} (v : Fin 4 → ℕ) (u : Fin n → Fin 4 → ℤ) (r : ℝ) : Prop :=
  ∀ s : Fin 4 → ℝ, ∃ (x : ℝ) (y : Fin n → ℝ), ∀ i,
    Safe r (s i+(v i:ℝ)*x+∑ j, y j*(u j i:ℝ))

def realShadow (v : Fin 4 → ℕ) (d : Fin 4 → ℝ) : Space :=
  project (ratios v) (fun i => d i.castSucc) (d (Fin.last 3))

/-- Reconstruct a target displacement from its image modulo the speed line. -/
theorem realize_of_mem {n : ℕ} {v : Fin 4 → ℕ} (hq : 0<lastSpeed v)
    {u : Fin n → Fin 4 → ℤ} {d : Fin 4 → ℝ}
    (target : realShadow v d ∈ span ℝ (Set.range (fun j => shadow v (u j)))) :
    ∃ (x : ℝ) (y : Fin n → ℝ), ∀ i, (v i:ℝ)*x+∑ j, y j*(u j i:ℝ) = d i := by
  obtain ⟨y,hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp target
  let q : ℝ := lastSpeed v
  have hq0 : q≠0 := by dsimp [q];exact_mod_cast hq.ne'
  let a := ∑ j, y j*(u j (Fin.last 3):ℝ)
  let x := (d (Fin.last 3)-a)/q
  refine ⟨x,y,fun i => Fin.lastCases ?_ (fun k => ?_) i⟩
  · change q*x+a=d (Fin.last 3)
    dsimp [x]
    field_simp [hq0]
    ring
  · have e := congrFun hy k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,shadow,realShadow,project] at e
    have eq (j) : y j*((u j k.castSucc:ℝ)-ratios v k*(u j (Fin.last 3):ℝ)) =
      y j*(u j k.castSucc:ℝ) - ratios v k*(y j*(u j (Fin.last 3):ℝ)) := by ring
    simp_rw [eq] at e
    rw [Finset.sum_sub_distrib,← Finset.mul_sum] at e
    change (∑ j, y j*(u j k.castSucc:ℝ)) - (v k.castSucc:ℝ)/q*a =
      d k.castSucc - (v k.castSucc:ℝ)/q*d (Fin.last 3) at e
    dsimp [x]
    field_simp [hq0] at e ⊢
    change (∑ j, y j*(u j k.castSucc:ℝ))*q - (v k.castSucc:ℝ)*a =
      q*d k.castSucc-(v k.castSucc:ℝ)*d 3 at e
    linear_combination e

theorem clearance_full {v : Fin 4 → ℕ} {u : Fin 3 → Fin 4 → ℤ} (hq : 0<lastSpeed v)
    (ind : LinearIndependent ℝ (fun j => shadow v (u j))) : Clearance v u (1/2) := by
  intro s
  let d (i : Fin 4) := 1/2 - s i
  have rank : Fintype.card (Fin 3) = Module.finrank ℝ Space := by simp [Space]
  have mem : realShadow v d ∈ span ℝ (Set.range (fun j => shadow v (u j))) := by
    rw [ind.span_eq_top_of_card_eq_finrank rank]
    exact Submodule.mem_top
  obtain ⟨x,y,hy⟩ := realize_of_mem hq mem
  refine ⟨x,y,fun i => ?_⟩
  have eq := hy i
  dsimp [d] at eq
  exact ⟨0,by push_cast;linarith,by push_cast;linarith⟩

end
end Shifted.Four
