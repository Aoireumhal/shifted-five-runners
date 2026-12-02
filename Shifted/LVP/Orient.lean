module
public import Shifted.LVP.OrderData
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FinCases
public meta import Shifted.LVP.OrderData
public meta import Mathlib.Data.Finset.Card
public meta import Mathlib.Tactic.FinCases

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Shifted.LVP.Geo

def source (o : Order) (i : J) : J := o.perm[i.val]?.getD 0
def sign (o : Order) (i : J) : ℤ := o.signs[i.val]?.getD 0
def target (o : Order) (k : T) : T := o.labels[k.val]?.getD 0
def unit (o : Order) (k : T) : ℤ := o.units[k.val]?.getD 0
def cf (k : T) (j : J) : ℤ := ((rootRows[k.val]?.getD [])[j.val]?).getD 0
def group (s : Fin 6) (j : J) : ℕ := ((blocks[s.val]?.getD [])[j.val]?).getD 0
def pair (i : I) : J×J := pairs[i.val]?.getD (0,0)

def orderLabels (o : Order) : Prop :=
  Function.Bijective (target o) ∧ (∀ k,unit o k=1 ∨ unit o k= -1) ∧
    ∀ k j, (∑ i : J, if source o i=j then cf k i*sign o i else 0)=unit o k*cf (target o k) j
instance (o : Order) : Decidable (orderLabels o) := by unfold orderLabels Function.Bijective Function.Injective Function.Surjective; infer_instance

def isOrdered (r : J → J) (o : Order) : Prop :=
  (∀ i,sign o i=1 ∨ sign o i= -1) ∧ ∀ i j : J, i<j →
    if group o.shape i=group o.shape j then
      r (source o i)=r (source o j) ∧ source o i<source o j
    else (r (source o i)<r (source o j) ∧ sign o i*sign o j=1) ∨
         (r (source o j)<r (source o i) ∧ sign o i*sign o j= -1)
instance (r : J → J) (o : Order) : Decidable (isOrdered r o) := by unfold isOrdered; infer_instance

def rankAt (r : Fin 3125) (i : J) : J := Fin.ofNat 5 (r.val / (5^i.val))
def code (r : J → J) : Fin 3125 := ⟨(r 0).val+5*(r 1).val+25*(r 2).val+125*(r 3).val+625*(r 4).val,by omega⟩

theorem rankAt_code (r : J → J) : rankAt (code r)=r := by
  funext i
  apply Fin.ext
  fin_cases i <;> simp [rankAt,code,Fin.ofNat] <;> omega

def selection (r : Fin 3125) : Option Order := do
  let i ← selectors[r.val]?
  orderTable[i]?

def identicallyRanked (r : J → J) := ∀ i,r i=r 0
instance (r : J → J) : Decidable (identicallyRanked r) := by unfold identicallyRanked; infer_instance

theorem all_labels : orderTable.all (fun o => decide (orderLabels o))=true := by native_decide

theorem all_orders : ∀ c : Fin 3125, identicallyRanked (rankAt c) ∨
    (selection c).any (fun o => decide (isOrdered (rankAt c) o))=true := by native_decide

attribute [local irreducible] selectors orderTable

set_option maxHeartbeats 400000 in
theorem order_exists (r : J → J) (h : ¬identicallyRanked r) :
    ∃ o : Order,isOrdered r o ∧ orderLabels o := by
  have c := all_orders (code r)
  rw [rankAt_code] at c
  obtain ⟨o,ho,hs⟩ := (Option.any_eq_true _ _).mp (c.resolve_left h)
  unfold selection at ho
  change (selectors[(code r).val]?).bind (fun i => orderTable[i]?) = some o at ho
  obtain ⟨i,_,hm⟩ := Option.bind_eq_some_iff.mp ho
  have member : o∈orderTable := Array.mem_of_getElem? hm
  exact ⟨o,of_decide_eq_true hs,of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp all_labels o member)⟩

def lowerSet (x : J → ℚ) (i : J) := Finset.univ.filter fun j => x j<x i

def orderRank (x : J → ℚ) (i : J) : J := ⟨(lowerSet x i).card,by
  have h : lowerSet x i ⊂ Finset.univ := Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.mpr
    ⟨i,Finset.mem_univ _,by simp [lowerSet]⟩
  simpa using Finset.card_lt_card h⟩

theorem rank_strict (x : J → ℚ) {i j : J} (h : x i<x j) : orderRank x i<orderRank x j := by
  change (lowerSet x i).card < (lowerSet x j).card
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_of_subset (show lowerSet x i ⊆ lowerSet x j from fun k hk =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2.trans h⟩) |>.mpr
  exact ⟨i,by simp [lowerSet,h],by simp [lowerSet]⟩

theorem rank_eq_of_eq (x : J → ℚ) {i j : J} (h : x i=x j) : orderRank x i=orderRank x j := by
  apply Fin.ext; simp [orderRank,lowerSet,h]

theorem slope_lt (x : J → ℚ) {i j : J} (h : orderRank x i<orderRank x j) : x i<x j := by
  rcases lt_trichotomy (x i) (x j) with v|v|v
  · exact v
  · exact False.elim (h.ne (rank_eq_of_eq x v))
  · exact False.elim ((rank_strict x v).not_gt h)

theorem slope_eq (x : J → ℚ) {i j : J} (h : orderRank x i=orderRank x j) : x i=x j := by
  rcases lt_trichotomy (x i) (x j) with v|v|v
  · exact False.elim ((rank_strict x v).ne h)
  · exact v
  · exact False.elim ((rank_strict x v).ne h.symm)
end Shifted.LVP.Geo
