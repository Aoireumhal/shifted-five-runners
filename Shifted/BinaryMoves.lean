module
public import Shifted.BinaryLift

@[expose] public section
namespace Shifted.Chart.Binary
open Submodule
open scoped BigOperators

abbrev words (C : Cols) := (List.finRange 8).map (effect C)

theorem mask_bits : ∀ i j k : Fin 5,
    ((1<<<i.val) ||| (1<<<j.val)).testBit k = decide (k=i ∨ k=j) := by decide

theorem free_bits {C : Cols} {i j : Fin 5} (yes : free (words C) i j=true) (b : Fin 5 → Bool) :
    ∃ a : Col, ∀ k, k≠i → k≠j → dot a (C k)=bitZ (b k) := by
  obtain ⟨w,hw,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp yes _ (List.mem_range.mpr (packed_lt b)))
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hw
  refine ⟨a,fun k hi hj => ?_⟩
  have e := congrArg (fun z : ℕ => z.testBit k) (beq_iff_eq.mp eq)
  rw [Nat.testBit_or (effect C a) _,Nat.testBit_or (pack b) _,mask_bits] at e
  simp [hi,hj] at e
  rw [← effect_bit,← packed_bits]
  simp only [numBit,e]

theorem unit_bits {C : Cols} {i j : Fin 5} (yes : units (words C) i j=true) (b : Fin 5 → Bool) :
    ∃ a : Col, ∀ k, dot a (C k)=bitZ (if k=i ∨ k=j then b k else false) := by
  obtain ⟨w,hw,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp yes _ (List.mem_range.mpr (packed_lt b)))
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hw
  refine ⟨a,fun k => ?_⟩
  have e := congrArg (fun z : ℕ => z.testBit k) (beq_iff_eq.mp eq)
  rw [Nat.testBit_and,mask_bits] at e
  rw [← effect_bit]
  by_cases h : k=i ∨ k=j
  · simp [h] at e ⊢
    rw [← packed_bits]
    simp only [numBit,e]
  · simp [h] at e ⊢
    simp [numBit,e,bitZ]

theorem pin_pair {A B : Matrix (Fin 3) (Fin 5) ℤ} (inW : ∀ r, castRow (B r)∈rowSpace A)
    {i j : Fin 5} (minor : Nonparallel B i j) (s : Fin 5 → ℝ) :
    ∃ d ∈ rowSpace A, s i+d i=1/4 ∧ s j+d j=1/4 := by
  obtain ⟨r,t,ne⟩ := minor
  let D : ℝ := (B r i:ℝ)*B t j-(B r j:ℝ)*B t i
  have D0 : D≠0 := by dsimp [D];exact_mod_cast ne
  let x := 1/4-s i
  let y := 1/4-s j
  let u := (x*B t j-y*B t i)/D
  let v := (y*B r i-x*B r j)/D
  refine ⟨u • castRow (B r)+v • castRow (B t),(rowSpace A).add_mem ((rowSpace A).smul_mem _ (inW r))
    ((rowSpace A).smul_mem _ (inW t)),?_,?_⟩ <;>
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,castRow,u,v,x,y] <;>
    field_simp [D0] <;> unfold D <;> ring

theorem choose_pin {B : Matrix (Fin 3) (Fin 5) ℤ} {i j k : Fin 5}
    (nonzero : ∃ s, B s i≠0) (sep : Nonparallel B j k) :
    Nonparallel B i j ∨ Nonparallel B i k := by
  by_contra! no
  obtain ⟨q,hq⟩ := nonzero
  obtain ⟨r,s,hn⟩ := sep
  have eq₁ (t) : B q i*B t j=B q j*B t i := sub_eq_zero.mp (not_ne_iff.mp (fun h => no.1 ⟨q,t,h⟩))
  have eq₂ (t) : B q i*B t k=B q k*B t i := sub_eq_zero.mp (not_ne_iff.mp (fun h => no.2 ⟨q,t,h⟩))
  have z : (B q i * B q i) * (B r j*B s k-B r k*B s j)=0 := by
    calc
      _=(B q i*B r j)*(B q i*B s k)-(B q i*B r k)*(B q i*B s j) := by ring
      _=_ := by rw [eq₁ r,eq₂ s,eq₂ r,eq₁ s];ring
  exact (mul_ne_zero (mul_ne_zero hq hq) hn) z

end Shifted.Chart.Binary
