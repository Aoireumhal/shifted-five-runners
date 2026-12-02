module
public import Shifted.Four.QuotientLattice
public import Shifted.Height

@[expose] public section
namespace Shifted.Four
noncomputable section
open Set Submodule Module MeasureTheory
open scoped BigOperators Pointwise

def shadow (v : Fin 4 → ℕ) (u : Fin 4 → ℤ) : Space :=
  project (ratios v) (fun i => (u i.castSucc:ℝ)) (u (Fin.last 3):ℝ)

theorem lattice_iff_shadow (v : Fin 4 → ℕ) (y : Space) :
    y ∈ lattice v ↔ ∃ u : Fin 4 → ℤ, shadow v u=y := by
  constructor
  · intro h
    obtain ⟨n,m,hn⟩ := lattice_mem.mp h
    refine ⟨Fin.lastCases (-m) n,?_⟩
    ext i
    simp only [shadow,project,Fin.lastCases_castSucc,Fin.lastCases_last,Int.cast_neg,hn i]
    ring
  · rintro ⟨u,rfl⟩
    refine lattice_mem.mpr ⟨fun i => u i.castSucc,-u (Fin.last 3),fun i => ?_⟩
    simp only [shadow,project,Int.cast_neg]
    ring

/-- A point in the projected dilation gives one real multiple of v approximating
all four components of its integral lift. This also includes the last component. -/
theorem near_of_shadow_dilation {v : Fin 4 → ℕ} (hq : 0<lastSpeed v) {u : Fin 4 → ℤ}
    {r : ℝ} (hr : 0≤r) (member : shadow v u ∈ r • body (ratios v)) :
    ∃ c : ℝ, ∀ i, |c*(v i:ℝ)-(u i:ℝ)|≤r := by
  obtain ⟨z,⟨x,t,hx,ht,rfl⟩,eq⟩ := member
  let q : ℝ := lastSpeed v
  have nonzero : q≠0 := by dsimp [q];exact_mod_cast hq.ne'
  let c : ℝ := ((u (Fin.last 3):ℝ)-r*t)/q
  refine ⟨c,fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
  · have ident : c*(v (Fin.last 3):ℝ)-(u (Fin.last 3):ℝ) = -r*t := by
      change c*q-_=_
      dsimp [c]
      field_simp [nonzero]
      ring
    rw [ident,abs_mul,abs_neg,abs_of_nonneg hr]
    simpa using mul_le_mul_of_nonneg_left ht hr
  · have h := congrFun eq j
    change r*(x j-(v j.castSucc:ℝ)/q*t) =
      (u j.castSucc:ℝ)-(v j.castSucc:ℝ)/q*(u (Fin.last 3):ℝ) at h
    have ident : c*(v j.castSucc:ℝ)-(u j.castSucc:ℝ) = -r*x j := by
      dsimp [c]
      field_simp [nonzero] at h ⊢
      change r*(x j*q-(v j.castSucc:ℝ)*t)=q*(u j.castSucc:ℝ)-(v j.castSucc:ℝ)*(u 3:ℝ) at h
      linear_combination h
    rw [ident,abs_mul,abs_neg,abs_of_nonneg hr]
    simpa using mul_le_mul_of_nonneg_left (hx j) hr

def minimum (v : Fin 4 → ℕ) (i : Fin 3) : ℝ :=
  ZLattice.successiveMinimum (lattice v) (body (ratios v)) i

theorem minimum_geometry {v : Fin 4 → ℕ} (pos : ∀ i, 0<v i) (prim : Primitive v) :
    (∀ i, 0<minimum v i) ∧ Monotone (minimum v) ∧
    (∏ i, minimum v i) ≤ 1/(∑ i, (v i:ℝ)) ∧
    ∃ (u : Fin 3 → Fin 4 → ℤ) (c : Fin 3 → ℝ),
      LinearIndependent ℝ (fun j => shadow v (u j)) ∧
      ∀ j i, |c j*(v i:ℝ)-(u j i:ℝ)|≤minimum v j := by
  let q := lastSpeed v
  have hq : 0<q := pos _
  let := discrete_lattice hq
  let := spans_lattice v
  let w := ratios v
  have hw (i : Fin 3) : 0<w i := div_pos (by exact_mod_cast pos i.castSucc) (by exact_mod_cast hq)
  have dim : Module.finrank ℝ Space = 3 := by simp [Space]
  have positive (i : Fin 3) : 0<minimum v i := by
    apply ZLattice.successiveMinimum_pos _ (convex_body w) (symmetric_body w) (interior_body w)
      (compact_body w).isBounded
    simpa only [dim] using i.isLt
  refine ⟨positive,?_,?_,?_⟩
  · intro i j le
    apply ZLattice.successiveMinimum_le_of_le le ?_ (convex_body w) (symmetric_body w) (interior_body w)
    simpa only [dim] using j.isLt
  · have h := minkowski_for_body hw (lattice v)
    rw [lattice_covolume hq prim] at h
    have total : (∑ i, (v i:ℝ)) = (1+∑ i,w i)*(q:ℝ) := by
      rw [Fin.sum_univ_castSucc,add_mul,one_mul,Finset.sum_mul]
      have q0 : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
      simp only [w,ratios]
      change _ + (q:ℝ) = (q:ℝ) + ∑ i : Fin 3, (v i.castSucc:ℝ)/(q:ℝ)*(q:ℝ)
      simp [q0,add_comm]
    have q0 : 0<(q:ℝ) := by exact_mod_cast hq
    have totalPos : 0<(∑ i, (v i:ℝ)) := Finset.sum_pos (fun i _ => by exact_mod_cast pos i) Finset.univ_nonempty
    apply (le_div_iff₀ totalPos).mpr
    rw [total,← mul_assoc]
    exact (le_div_iff₀ q0).mp h
  · obtain ⟨b,hb,ind,rad⟩ := ZLattice.exists_linearIndependent_mem_smul_successiveMinimum (lattice v)
      (convex_body w) (symmetric_body w) (interior_body w) (compact_body w).isBounded (compact_body w).isClosed
    let e : Fin 3 ≃ Fin (Module.finrank ℝ Space) := finCongr dim.symm
    choose u hu using fun j : Fin 3 => (lattice_iff_shadow v _).mp (hb (e j))
    have close (j : Fin 3) : ∃ c : ℝ, ∀ i, |c*(v i:ℝ)-(u j i:ℝ)|≤minimum v j := by
      apply near_of_shadow_dilation hq (positive j).le
      rw [hu]
      exact rad (e j)
    choose c hc using close
    refine ⟨u,c,?_,hc⟩
    rw [show (fun j => shadow v (u j)) = b ∘ e from funext hu]
    exact ind.comp e e.injective

end
end Shifted.Four
