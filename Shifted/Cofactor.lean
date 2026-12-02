module
public import Shifted.Hyperplane

@[expose] public section
namespace Shifted.Chart
noncomputable section
open Set Submodule Module MeasureTheory
open scoped BigOperators Pointwise Matrix

def castRow (a : Fin 5 → ℤ) : Fin 5 → ℝ := fun i => (a i:ℝ)

def cofactor (A : Matrix (Fin 4) (Fin 5) ℤ) (i : Fin 5) : ℤ :=
  (-1)^(i.val) * (A.submatrix id i.succAbove).det

def bordered (A : Matrix (Fin 4) (Fin 5) ℤ) (d : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of (Fin.cons d (fun k => castRow (A k)))

theorem det_bordered (A : Matrix (Fin 4) (Fin 5) ℤ) (d : Fin 5 → ℝ) :
    (bordered A d).det = form (cofactor A) d := by
  rw [Matrix.det_succ_row_zero,form]
  apply Finset.sum_congr rfl
  intro i _
  have eq : (bordered A d).submatrix Fin.succ i.succAbove =
      (A.submatrix id i.succAbove).map (fun z : ℤ => (z:ℝ)) := by
    ext k j
    simp [bordered,Matrix.submatrix_apply,castRow]
  rw [eq,← Int.cast_det]
  simp [bordered,cofactor]
  ring

theorem det_zero_iff_mem (A : Matrix (Fin 4) (Fin 5) ℤ)
    (ind : LinearIndependent ℝ (fun k => castRow (A k))) (d : Fin 5 → ℝ) :
    (bordered A d).det=0 ↔ d ∈ span ℝ (Set.range (fun k => castRow (A k))) := by
  let B := bordered A d
  have iff : LinearIndependent ℝ (Fin.cons d (fun k => castRow (A k))) ↔ B.det≠0 := by
    change LinearIndependent ℝ B.row ↔ _
    rw [Matrix.linearIndependent_row_iff_isUnit,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  rw [linearIndependent_finCons] at iff
  tauto

theorem cofactor_ne (A : Matrix (Fin 4) (Fin 5) ℤ)
    (ind : LinearIndependent ℝ (fun k => castRow (A k))) : cofactor A ≠ 0 := by
  intro zero
  have proper : span ℝ (Set.range fun k => castRow (A k)) ≠ ⊤ := by
    intro eq
    have dim := finrank_span_eq_card ind
    rw [eq] at dim
    norm_num at dim
  obtain ⟨d,nd⟩ := SetLike.exists_notMem_of_ne_top _ proper
  apply nd ((det_zero_iff_mem A ind d).mp ?_)
  simp [det_bordered,zero,form]

/-- A real displacement with zero primitive cofactor form belongs to the full
rank-four orbit. The cofactor is obtained from four integer rows. -/
theorem primitive_annihilator (A : Matrix (Fin 4) (Fin 5) ℤ)
    (ind : LinearIndependent ℝ (fun k => castRow (A k))) :
    ∃ h b : Fin 5 → ℤ, (∑ i, h i*b i=1) ∧ ∀ d, form h d=0 ↔
      d ∈ span ℝ (Set.range (fun k => castRow (A k))) := by
  obtain ⟨h,b,g,gn,eq,bez⟩ := primitive_normal _ (cofactor_ne A ind)
  refine ⟨h,b,bez,fun d => ?_⟩
  have mul_eq : form (cofactor A) d = (g:ℝ)*form h d := by
    simp only [form,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [eq i,Int.cast_mul,mul_assoc]
  have g0 : (g:ℝ)≠0 := by exact_mod_cast gn
  rw [← det_zero_iff_mem A ind d,det_bordered,mul_eq]
  simp [g0]

end
end Shifted.Chart
