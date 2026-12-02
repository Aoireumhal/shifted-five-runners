module
public import Shifted.ShapeKeys
public import Std.Data.HashSet.Lemmas

@[expose] public section
namespace Shifted.Shape
set_option maxHeartbeats 1600000
open AtlasIndex

def AllShapes (p k : ℕ) := ∀ f : Fin 5 → ℕ, (∀ i,f i<64) → key f=k → Works p f

theorem all_of_works {p : ℕ} {g : Fin 5 → ℕ} (bounded : ∀ i,g i<64) (h : Works p g) : AllShapes p (key g) := by
  rintro f bound eq v mono pos nonzero ⟨e,matchF⟩
  obtain ⟨t,matchG⟩ := match_of_key bound bounded eq
  exact h v mono pos nonzero ⟨t.trans e,fun i => (matchF (t i)).trans (matchG i)⟩

def multipliers (p : ℕ) : List (ℕ × ℕ) := (List.range (p/2+1)).flatMap fun t =>
  (List.range p).filterMap fun m => if (m*t)%p=1 then some (t,m) else none

theorem multiplier_unit {p t m : ℕ} (hp : 1<p) (mem : (t,m)∈multipliers p) :
    Int.ModEq (p:ℤ) ((m:ℤ)*t) 1 := by
  obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp mem
  obtain ⟨q,_,eq⟩ := List.mem_filterMap.mp hs
  split at eq
  next one =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    change ((q:ℤ)*s)%(p:ℤ)=1%(p:ℤ)
    have small : (1:ℤ)<p := by exact_mod_cast hp
    rw [Int.emod_eq_of_lt (by decide) small]
    exact_mod_cast one
  · contradiction

def keysFor (p t : ℕ) (w : Fin 5 → ℕ) : List ℕ :=
  let x (i : Fin 5) := unsigned p (t*w i)
  key x :: (List.finRange 5).flatMap fun o =>
    if w o=0 && (List.finRange 5).all (fun i => i==o || w i != 0) then
      (List.finRange 5).filterMap fun j => if j=o then none else some (key (fun i => if i=o then x j else x i))
    else []

attribute [local irreducible] key

theorem keysFor_sound (four : FourSpeed) {p t m : ℕ} (hp : 0<p) (small : p<128)
    (inv : Int.ModEq (p:ℤ) ((m:ℤ)*t) 1) (w : Fin 5 → ℕ) (grid : GridOn w p (fun i => w i≠0))
    {k : ℕ} (mem : k∈keysFor p t w) : AllShapes p k := by
  let x (i : Fin 5) := unsigned p (t*w i)
  let extra (o : Fin 5) : List ℕ :=
    if w o=0 && (List.finRange 5).all (fun i => i==o || w i != 0) then
      (List.finRange 5).filterMap fun j => if j=o then none else some (key (fun i => if i=o then x j else x i))
    else []
  change k∈key x :: (List.finRange 5).flatMap extra at mem
  rcases List.mem_cons.mp mem with h|other
  · rw [h]
    exact all_of_works (g:=x) (fun _ => unsigned_small small _) (of_positive four hp inv grid)
  obtain ⟨o,_,h⟩ := List.mem_flatMap.mp other
  unfold extra at h
  by_cases good : (w o=0 && (List.finRange 5).all (fun i => i==o || w i != 0)) = true
  · rw [ite_eq_left good] at h
    obtain ⟨j,_,eq⟩ := List.mem_filterMap.mp h
    by_cases ne : j=o
    · simp only [ne,ite_true] at eq
      contradiction
    rw [ite_eq_right ne] at eq
    let dup (i : Fin 5) := if i=o then x j else x i
    have id : key dup=k := Option.some.inj eq
    have active (i : Fin 5) (hi : i≠o) : w i≠0 := by
      have yes := List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).2 i (List.mem_finRange i)
      simpa [hi] using yes
    have bound (i : Fin 5) : dup i<64 := by
      dsimp [dup];split <;> exact unsigned_small small _
    have wk : Works p dup := of_duplicate hp inv w o j ne active grid
    rw [← id]
    exact all_of_works (g:=dup) bound wk
  · rw [ite_eq_right good] at h
    contradiction

def extend (p : ℕ) (units : List (ℕ × ℕ)) (s : Std.HashSet ℕ) (code : ℕ) : Std.HashSet ℕ :=
  units.foldl (fun a u => a.insertMany (keysFor p u.1 (Atlas.decode code))) s

def table (p : ℕ) (bs : List (Block p)) : Std.HashSet ℕ :=
  let units := multipliers p
  (bs.flatMap Subtype.val).foldl (extend p units) ∅

theorem fold_valid {α β : Type*} (P : β → Prop) (xs : List α) (f : β → α → β)
    (ok : ∀ a∈xs, ∀ s, P s → P (f s a)) {base : β} (init : P base) : P (xs.foldl f base) := by
  induction xs generalizing base with
  | nil => exact init
  | cons h t ih =>
    apply ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))
    exact ok h List.mem_cons_self base init

theorem table_sound (four : FourSpeed) {p : ℕ} (hp : 1<p) (small : p<128) (bs : List (Block p)) :
    ∀ k∈table p bs, AllShapes p k := by
  let P (x : Std.HashSet ℕ) := ∀ k∈x, AllShapes p k
  apply fold_valid P
  · intro code mem s hs
    obtain ⟨block,_,hm⟩ := List.mem_flatMap.mp mem
    have grid := block.property code hm
    apply fold_valid P
    · rintro ⟨t,m⟩ hu x hx k hk
      rcases Std.HashSet.mem_insertMany_list.mp hk with old|new
      · exact hx k old
      · exact keysFor_sound four (by omega) small (multiplier_unit hp hu) _ grid (List.contains_iff_mem.mp new)
    · exact hs
  · intro k h
    simp at h

end Shifted.Shape
