module
public import Shifted.BinaryPlan

@[expose] public section
namespace Shifted.Chart.Binary
open scoped BigOperators
open Submodule

def entry (B : Matrix (Fin 3) (Fin 5) ℤ) (a : Col) (i : Fin 5) : ℤ :=
  ∑ j : Fin 3, numBit a j * B j i

def labels (B : Matrix (Fin 3) (Fin 5) ℤ) (C : Cols) : Prop :=
  ∀ j i, Int.ModEq 2 (B j i) (numBit (C i) j)

theorem exists_labels (B : Matrix (Fin 3) (Fin 5) ℤ) : ∃ C, labels B C := by
  have all : ∀ b : Fin 3 → Bool, ∃ c : Col, ∀ j : Fin 3, numBit c j=bitZ (b j) := by decide
  choose C hC using fun i : Fin 5 => all (fun j => decide ((B j i)%2=1))
  refine ⟨C,fun j i => ?_⟩
  rw [hC]
  change (B j i)%2=_
  rcases Int.emod_two_eq_zero_or_one (B j i) with h|h <;> simp [h,bitZ]

theorem entry_mod {B : Matrix (Fin 3) (Fin 5) ℤ} {C : Cols} (h : labels B C) (a : Col) (i : Fin 5) :
    entry B a i%2=dot a (C i) := by
  have eq := (((h 0 i).mul_left (numBit a 0)).add ((h 1 i).mul_left (numBit a 1))).add
    ((h 2 i).mul_left (numBit a 2))
  change (_+_+_)%2=(_+_+_)%2 at eq
  simpa [entry,Fin.sum_univ_succ,dot,add_assoc] using eq

theorem independent_binary {B : Matrix (Fin 3) (Fin 5) ℤ} {C : Cols} (h : labels B C)
    (ind : IndependentModTwo B) {a : Col} (vanish : effect C a=0) : a=0 := by
  have all (i) : Even (entry B a i) := by
    have eq := effect_bit C a i
    rw [vanish] at eq
    have zero : numBit 0 i=0 := by simp [numBit]
    have rem := (entry_mod h a i).trans (eq.symm.trans zero)
    exact ⟨entry B a i/2,by omega⟩
  have zeros := ind (fun j => a.val.testBit j) all
  have bits : ∀ n : Col, (∀ j : Fin 3, n.val.testBit j=false) → n=0 := by decide
  exact bits a zeros

def Nonparallel (B : Matrix (Fin 3) (Fin 5) ℤ) (i j : Fin 5) : Prop :=
  ∃ r s, B r i*B s j-B r j*B s i ≠ 0

theorem nonparallel_sep {B : Matrix (Fin 3) (Fin 5) ℤ} {C : Cols} (h : labels B C) {i j : Fin 5}
    (yes : sep C i j=true) : Nonparallel B i j := by
  obtain ⟨r,_,hr⟩ := List.any_eq_true.mp yes
  obtain ⟨s,_,hs⟩ := List.any_eq_true.mp hr
  refine ⟨r,s,fun zero => ?_⟩
  have eq := ((h r i).mul (h s j)).sub ((h r j).mul (h s i))
  change (_-_)%2=(_-_)%2 at eq
  simp only [beq_iff_eq] at hs
  rw [zero,hs] at eq
  norm_num at eq

theorem half_mem {A B : Matrix (Fin 3) (Fin 5) ℤ} (inW : ∀ j, castRow (B j)∈rowSpace A) (a : Col) :
    (fun i => (entry B a i:ℝ)/2) ∈ rowSpace A := by
  have mem := (rowSpace A).sum_mem (t:=(Finset.univ : Finset (Fin 3))) (fun j _ =>
    (rowSpace A).smul_mem ((numBit a j:ℝ)/2) (inW j))
  convert mem using 1
  ext i
  simp [entry,castRow,Finset.sum_div,mul_div_assoc,div_mul_eq_mul_div]

/-- Any integer half-translation preserves the safety of an exact quarter turn. -/
theorem pinned_safe (m : ℤ) : Safe (1/4) (1/4+(m:ℝ)/2) := by
  rcases Int.emod_two_eq_zero_or_one m with h|h
  · have hm : m=2*(m/2) := by omega
    have eq : 1/4+(m:ℝ)/2=(1/4:ℝ)+(m/2:ℤ) := by
      have hx : (m:ℝ)=2*((m/2:ℤ):ℝ) := by exact_mod_cast hm
      linarith
    exact eq ▸ safe_add_int (show Safe (1/4:ℝ) (1/4:ℝ) from ⟨0,by norm_num,by norm_num⟩) (m/2)
  · have hm : m=2*(m/2)+1 := by omega
    have eq : 1/4+(m:ℝ)/2=(3/4:ℝ)+(m/2:ℤ) := by
      have hx : (m:ℝ)=2*((m/2:ℤ):ℝ)+1 := by exact_mod_cast hm
      linarith
    rw [eq]
    exact safe_add_int (show Safe (1/4:ℝ) (3/4:ℝ) from ⟨0,by norm_num,by norm_num⟩) (m/2)

theorem realize_bit {x : ℝ} {m : ℤ} {b : Bool} (eq : m%2=bitZ b)
    (safe : Safe (1/4) (x+(bitZ b:ℝ)/2)) : Safe (1/4) (x+(m:ℝ)/2) := by
  have intEq : m=bitZ b+2*(m/2) := by omega
  have realEq : (m:ℝ)=(bitZ b:ℝ)+2*((m/2:ℤ):ℝ) := by exact_mod_cast intEq
  convert safe_add_int safe (m/2) using 1
  linarith

theorem choose_bits (s : Fin 5 → ℝ) : ∃ b : Fin 5 → Bool, ∀ i, Safe (1/4) (s i+(bitZ (b i):ℝ)/2) := by
  choose m eq safe using fun i => safe_at_antipodes (s i)
  refine ⟨fun i => decide (m i=1),fun i => ?_⟩
  rcases eq i with e|e <;> simpa [e,bitZ] using safe i

end Shifted.Chart.Binary
