module
public import Shifted.HeightBound
public import Shifted.BinaryGeometry

@[expose] public section
namespace Shifted.Chart
open Submodule
open scoped BigOperators
open Binary
noncomputable section

private theorem quarter_target (classifier : ∀ C : Cols, ∃ n, valid C n=true) (v : Fin 5 → ℕ) (u : Fin 2 → Fin 5 → ℤ) (mono : StrictMono v)
    (pos : ∀ i, 0<v i) (ind : LinearIndependent ℝ (fun j => shadow v (u j))) (s : Fin 5 → ℝ) :
    QuarterTarget (allRows v u) s := by
  let A := allRows v u
  have indA := independent_rows (v:=v) (pos (Fin.last 4)) ind
  obtain ⟨B,inW,indB,ind2⟩ := saturated_rows A indA
  obtain ⟨C,lab⟩ := exists_labels B
  have main : castRow (mainRow v)∈rowSpace A := Submodule.subset_span ⟨0,by ext j;simp [A,allRows,castRow]⟩
  have cols := nonzero_columns pos main inW indA indB
  obtain ⟨n,pass⟩ := classifier C
  unfold valid at pass
  dsimp only at pass
  split at pass
  · obtain ⟨a,_,lhs⟩ := List.any_eq_true.mp pass
    simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at lhs
    exact False.elim (lhs.1 (independent_binary lab ind2 lhs.2))
  · simp only [Bool.and_eq_true,bne_iff_ne] at pass
    exact pinned_target inW lab (nonparallel_sep lab pass.2) pass.1.2 s
  · simp only [Bool.and_eq_true,bne_iff_ne] at pass
    rcases choose_pin (cols _) (nonparallel_sep lab pass.2) with j|k
    · exact pinned_target inW lab j pass.1.1.2 s
    · exact pinned_target inW lab k pass.1.2 s
  · simp only [Bool.and_eq_true,bne_iff_ne] at pass
    exact singletons_target mono pos main inW lab pass.1 pass.2 s

/-- Every rank-three integer runner orbit attains quarter-circle clearance
for five moving speeds with arbitrary real phases. -/
theorem two_auxiliary_of_plans (classifier : ∀ C : Cols, ∃ n, valid C n=true) : TwoAuxiliaryClearance := by
  intro v u mono pos ind s
  obtain ⟨d,hd,good⟩ := quarter_target classifier v u mono pos ind s
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hd
  refine ⟨c 0,fun j => c j.succ,fun i => ?_⟩
  have eq := congrFun hc i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at eq
  rw [Fin.sum_univ_succ] at eq
  simp only [allRows,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,castRow,mainRow,Int.cast_natCast] at eq
  convert good i using 1
  linarith only [eq]

end
end Shifted.Chart
