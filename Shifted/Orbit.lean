module
public import Shifted.Minima

@[expose] public section
namespace Shifted.Chart
noncomputable section
open Set Submodule Module MeasureTheory
open scoped BigOperators Pointwise

/-- Safe radius guaranteed on an orbit with specified integral directions. -/
def Clearance {n : ℕ} (v : Fin 5 → ℕ) (u : Fin n → Fin 5 → ℤ) (r : ℝ) : Prop :=
  ∀ s : Fin 5 → ℝ, ∃ (x : ℝ) (y : Fin n → ℝ), ∀ i,
    Safe r (s i+(v i:ℝ)*x+∑ j, y j*(u j i:ℝ))

def realShadow (v : Fin 5 → ℕ) (d : Fin 5 → ℝ) : Space :=
  project (ratios v) (fun i => d i.castSucc) (d (Fin.last 4))

/-- Reconstruct a target displacement from its image modulo the speed line. -/
theorem realize_of_mem {n : ℕ} {v : Fin 5 → ℕ} (hq : 0<lastSpeed v)
    {u : Fin n → Fin 5 → ℤ} {d : Fin 5 → ℝ}
    (target : realShadow v d ∈ span ℝ (Set.range (fun j => shadow v (u j)))) :
    ∃ (x : ℝ) (y : Fin n → ℝ), ∀ i, (v i:ℝ)*x+∑ j, y j*(u j i:ℝ) = d i := by
  obtain ⟨y,hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp target
  let q : ℝ := lastSpeed v
  have hq0 : q≠0 := by dsimp [q];exact_mod_cast hq.ne'
  let a := ∑ j, y j*(u j (Fin.last 4):ℝ)
  let x := (d (Fin.last 4)-a)/q
  refine ⟨x,y,fun i => Fin.lastCases ?_ (fun k => ?_) i⟩
  · change q*x+a=d (Fin.last 4)
    dsimp [x]
    field_simp [hq0]
    ring
  · have e := congrFun hy k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,shadow,realShadow,project] at e
    have eq (j) : y j*((u j k.castSucc:ℝ)-ratios v k*(u j (Fin.last 4):ℝ)) =
      y j*(u j k.castSucc:ℝ) - ratios v k*(y j*(u j (Fin.last 4):ℝ)) := by ring
    simp_rw [eq] at e
    rw [Finset.sum_sub_distrib,← Finset.mul_sum] at e
    change (∑ j, y j*(u j k.castSucc:ℝ)) - (v k.castSucc:ℝ)/q*a =
      d k.castSucc - (v k.castSucc:ℝ)/q*d (Fin.last 4) at e
    dsimp [x]
    field_simp [hq0] at e ⊢
    change (∑ j, y j*(u j k.castSucc:ℝ))*q - (v k.castSucc:ℝ)*a =
      q*d k.castSucc-(v k.castSucc:ℝ)*d 4 at e
    linear_combination e

theorem clearance_four {v : Fin 5 → ℕ} {u : Fin 4 → Fin 5 → ℤ} (hq : 0<lastSpeed v)
    (ind : LinearIndependent ℝ (fun j => shadow v (u j))) : Clearance v u (1/2) := by
  intro s
  let d (i : Fin 5) := 1/2 - s i
  have rank : Fintype.card (Fin 4) = Module.finrank ℝ Space := by simp [Space]
  have mem : realShadow v d ∈ span ℝ (Set.range (fun j => shadow v (u j))) := by
    rw [ind.span_eq_top_of_card_eq_finrank rank]
    exact Submodule.mem_top
  obtain ⟨x,y,hy⟩ := realize_of_mem hq mem
  refine ⟨x,y,fun i => ?_⟩
  have eq := hy i
  dsimp [d] at eq
  exact ⟨0,by push_cast;linarith,by push_cast;linarith⟩

theorem cross_of_shadow {v : Fin 5 → ℕ} {d : Fin 5 → ℤ} (hq : 0<lastSpeed v)
    (ne : shadow v d ≠ 0) : ∃ i j, (v i:ℤ)*d j ≠ (v j:ℤ)*d i := by
  by_contra! eq
  apply ne
  ext i
  have e := congrArg (fun z : ℤ => (z:ℝ)) (eq i.castSucc (Fin.last 4))
  push_cast at e
  have nonzero : (lastSpeed v:ℝ)≠0 := by exact_mod_cast hq.ne'
  change (d i.castSucc:ℝ)-(v i.castSucc:ℝ)/(lastSpeed v:ℝ)*(d (Fin.last 4):ℝ)=0
  field_simp [nonzero]
  change (v i.castSucc:ℝ)*(d (Fin.last 4):ℝ) = (lastSpeed v:ℝ)*(d i.castSucc:ℝ) at e
  linear_combination -e

theorem clearance_one (four : FourSpeed) (lvp : FiveVectorLonely) {v : Fin 5 → ℕ}
    (mono : StrictMono v) (pos : ∀ i, 0<v i) {u : Fin 1 → Fin 5 → ℤ}
    (ind : LinearIndependent ℝ (fun j => shadow v (u j))) : Clearance v u (1/5) := by
  have cross := cross_of_shadow (v:=v) (pos (Fin.last 4)) (ind.ne_zero 0)
  have pack := (compression_of_lonely lvp) v (u 0) mono pos cross
  intro s
  obtain ⟨x,y,h⟩ := plane_good_of_compression four mono pos pack s
  exact ⟨x,fun _ => y,fun i => by simpa [mul_comm] using h i⟩

end
end Shifted.Chart
