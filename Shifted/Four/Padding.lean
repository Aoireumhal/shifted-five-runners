module
public import Shifted.Four.Orbit
public import Shifted.HeightBound
@[expose] public section
namespace Shifted.Four
noncomputable section
open Set Submodule Module
open scoped BigOperators

/-- Add a fifth runner with an independent phase control. Its speed keeps the extended list ordered. -/
def extended (v : Fin 4 → ℕ) : Fin 5 → ℕ := Fin.lastCases (v 3+1) v

def extendedAux {n : ℕ} (u : Fin n → Fin 4 → ℤ) : Fin (n+1) → Fin 5 → ℤ :=
  Fin.cons (Fin.lastCases 1 (fun _ => 0)) (fun k => Fin.lastCases 0 (u k))

private theorem extended_mono {v : Fin 4 → ℕ} (hv : StrictMono v) : StrictMono (extended v) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · exact hv (by decide : (0:Fin 4)<1)
  · exact hv (by decide : (1:Fin 4)<2)
  · exact hv (by decide : (2:Fin 4)<3)
  · exact Nat.lt_succ_self _

private theorem extended_pos {v : Fin 4 → ℕ} (hv : ∀ i,0<v i) (i : Fin 5) : 0<extended v i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact Nat.zero_lt_succ _
  · simpa only [extended,Fin.lastCases_castSucc] using hv j

private def projector (v : Fin 4 → ℕ) : (Fin 4 → ℝ) →ₗ[ℝ] Space where
  toFun := realShadow v
  map_add' x y := by ext i; dsimp [realShadow,project];ring
  map_smul' r x := by ext i; dsimp [realShadow,project];ring

private theorem padded_independent {n : ℕ} {v : Fin 4 → ℕ} (pos : ∀ i,0<v i) {u : Fin n → Fin 4 → ℤ}
    (ind : LinearIndependent ℝ (fun j => shadow v (u j))) :
    LinearIndependent ℝ (fun j => Chart.shadow (extended v) (extendedAux u j)) := by
  let q := (v 3:ℝ)+1
  let first (i : Fin 4) : ℝ := -(v i:ℝ)/q
  let other (j : Fin n) (i : Fin 4) : ℝ := (u j i:ℝ)
  have rows : (fun j => Chart.shadow (extended v) (extendedAux u j))=Fin.cons first other := by
    funext j i
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [Chart.shadow,Chart.project,Chart.ratios,Chart.lastSpeed,extended,extendedAux,Fin.cons_zero,Fin.lastCases_castSucc,Fin.lastCases_last,Int.cast_zero,Int.cast_one,Nat.cast_add,Nat.cast_one,mul_one,zero_sub,first,q,neg_div]
    · simp only [Chart.shadow,Chart.project,Chart.ratios,Chart.lastSpeed,extended,extendedAux,Fin.cons_succ,Fin.lastCases_castSucc,Fin.lastCases_last,Int.cast_zero,mul_zero,sub_zero,other]
  have projected : (projector v) ∘ other = fun j => shadow v (u j) := rfl
  have qn : q≠0 := by dsimp [q];positivity
  have pn : (v 3:ℝ)≠0 := by exact_mod_cast (pos 3).ne'
  have zero : projector v first=0 := by
    funext i
    change -(v i.castSucc:ℝ)/q-(v i.castSucc:ℝ)/(v 3:ℝ)*(-(v 3:ℝ)/q)=0
    field_simp;ring
  rw [rows,linearIndependent_finCons]
  refine ⟨ind.of_comp (f:=projector v) (v:=other),?_⟩
  intro mem
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp mem
  have hh := congrArg (projector v) hc
  rw [map_sum,zero] at hh
  simp only [map_smul] at hh
  have vanish := Fintype.linearIndependent_iff.mp ind c hh
  have eq : first=0 := by simpa [vanish] using hc.symm
  have last := congrFun eq 3
  change -(v 3:ℝ)/q=0 at last
  exact (div_ne_zero (neg_ne_zero.mpr pn) qn) last

private theorem restrict_clearance {n : ℕ} {v : Fin 4 → ℕ} {u : Fin n → Fin 4 → ℤ} {r : ℝ}
    (h : Chart.Clearance (extended v) (extendedAux u) r) : Clearance v u r := by
  intro s
  obtain ⟨x,y,hs⟩ := h (Fin.lastCases 0 s)
  refine ⟨x,fun j => y j.succ,fun i => ?_⟩
  have k := hs i.castSucc
  simpa [Fin.sum_univ_succ,extended,extendedAux] using k

theorem clearance_plane (two : Chart.TwoAuxiliaryClearance) {v : Fin 4 → ℕ} (mono : StrictMono v)
    (pos : ∀ i,0<v i) {u : Fin 1 → Fin 4 → ℤ} (ind : LinearIndependent ℝ (fun j => shadow v (u j))) :
    Clearance v u (1/4) := restrict_clearance (two (extended v) _ (extended_mono mono) (extended_pos pos) (padded_independent pos ind))

theorem clearance_space {v : Fin 4 → ℕ} (mono : StrictMono v) (pos : ∀ i,0<v i) {u : Fin 2 → Fin 4 → ℤ}
    (ind : LinearIndependent ℝ (fun j => shadow v (u j))) : Clearance v u (1/3) :=
  restrict_clearance (Chart.clearance_three (extended_mono mono) (extended_pos pos) (padded_independent pos ind))
end
end Shifted.Four
