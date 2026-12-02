module
public import Shifted.BinaryMoves
public import Shifted.ThreeSpeed

@[expose] public section
namespace Shifted.Chart.Binary
open Submodule
open scoped BigOperators
noncomputable section

abbrev QuarterTarget (A : Matrix (Fin 3) (Fin 5) ℤ) (s : Fin 5 → ℝ) :=
  ∃ d ∈ rowSpace A, ∀ i, Safe (1/4) (s i+d i)

theorem pinned_target {A B : Matrix (Fin 3) (Fin 5) ℤ} {C : Cols}
    (inW : ∀ r, castRow (B r)∈rowSpace A) (lab : labels B C) {i j : Fin 5}
    (minor : Nonparallel B i j) (surj : free (words C) i j=true) (s : Fin 5 → ℝ) : QuarterTarget A s := by
  obtain ⟨d,hd,one,two⟩ := pin_pair inW minor s
  obtain ⟨b,hb⟩ := choose_bits (fun k => s k+d k)
  obtain ⟨a,ha⟩ := free_bits surj b
  refine ⟨d+(fun k => (entry B a k:ℝ)/2),(rowSpace A).add_mem hd (half_mem inW a),fun k => ?_⟩
  change Safe (1/4) (s k+(d k+(entry B a k:ℝ)/2))
  rw [← add_assoc]
  by_cases ki : k=i
  · subst k;rw [one];exact pinned_safe _
  by_cases kj : k=j
  · subst k;rw [two];exact pinned_safe _
  exact realize_bit ((entry_mod lab a k).trans (ha k ki kj)) (hb k)

theorem complement_card : ∀ i j : Fin 5, i≠j → Fintype.card {k : Fin 5 // k≠i ∧ k≠j}=3 := by decide

theorem singletons_target {A B : Matrix (Fin 3) (Fin 5) ℤ} {C : Cols}
    {v : Fin 5 → ℕ} (mono : StrictMono v) (pos : ∀ k, 0<v k) (main : castRow (mainRow v) ∈ rowSpace A)
    (inW : ∀ r, castRow (B r)∈rowSpace A) (lab : labels B C) {i j : Fin 5}
    (ne : i≠j) (unitsOK : units (words C) i j=true) (s : Fin 5 → ℝ) : QuarterTarget A s := by
  let T := {k : Fin 5 // k≠i ∧ k≠j}
  let e : Fin 3 ≃ T := (Fintype.equivFinOfCardEq (complement_card i j ne)).symm
  let speed (k : Fin 3) := v (e k).val
  obtain ⟨t,ht⟩ := all_three_speeds speed (mono.injective.comp (Subtype.val_injective.comp e.injective))
    (fun k => pos _) (fun k => s (e k).val)
  let d := t • castRow (mainRow v)
  have old (k : Fin 5) (ki : k≠i) (kj : k≠j) : Safe (1/4) (s k+d k) := by
    have h := ht (e.symm ⟨k,ki,kj⟩)
    simpa [speed,d,castRow,mainRow,mul_comm] using h
  obtain ⟨b,hb⟩ := choose_bits (fun k => s k+d k)
  obtain ⟨a,ha⟩ := unit_bits unitsOK b
  refine ⟨d+(fun k => (entry B a k:ℝ)/2),(rowSpace A).add_mem ((rowSpace A).smul_mem t main) (half_mem inW a),fun k => ?_⟩
  change Safe (1/4) (s k+(d k+(entry B a k:ℝ)/2))
  rw [← add_assoc]
  apply realize_bit ((entry_mod lab a k).trans (ha k))
  by_cases h : k=i ∨ k=j
  · simpa [h] using hb k
  · simpa [h,bitZ] using old k (fun e => h (Or.inl e)) (fun e => h (Or.inr e))

theorem nonzero_columns {A B : Matrix (Fin 3) (Fin 5) ℤ} {v : Fin 5 → ℕ} (pos : ∀ i,0<v i)
    (main : castRow (mainRow v)∈rowSpace A) (inW : ∀ r, castRow (B r)∈rowSpace A)
    (indA : LinearIndependent ℝ (fun r => castRow (A r))) (indB : LinearIndependent ℝ (fun r => castRow (B r))) :
    ∀ i, ∃ r, B r i≠0 := by
  have sub : rowSpace B≤rowSpace A := Submodule.span_le.mpr (by rintro _ ⟨r,rfl⟩;exact inW r)
  have eq := Submodule.eq_of_le_of_finrank_eq sub ((finrank_span_eq_card indB).trans (finrank_span_eq_card indA).symm)
  rw [← eq] at main
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp main
  intro i
  by_contra! zero
  have h := congrFun hc i
  simp [castRow,mainRow,zero] at h
  exact (pos i).ne' (by exact_mod_cast h.symm)

end
end Shifted.Chart.Binary
