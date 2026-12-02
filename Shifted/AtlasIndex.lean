module
public import Shifted.ActiveAtlas

@[expose] public section
namespace Shifted.AtlasIndex

abbrev Property (p code : ℕ) := GridOn (Atlas.decode code) p (fun i => Atlas.decode code i≠0)
abbrev Block (p : ℕ) := {xs : List ℕ // ∀ n∈xs, Property p n}

def of_full {p : ℕ} (xs : List ℕ) (h : ∀ n∈xs, GridOn (Atlas.decode n) p (fun _ => True)) : Block p :=
  ⟨xs,fun n m b => (h n m b).imp (fun _ hk i _ => hk i trivial)⟩

def collect {p : ℕ} (bs : List (Block p)) : Array ℕ := ((bs.flatMap Subtype.val).mergeSort).toArray

theorem mem_collect {p code : ℕ} {bs : List (Block p)} (mem : code∈collect bs) : Property p code := by
  obtain ⟨row,_,h⟩ := List.mem_flatMap.mp (by simpa [collect] using mem : code∈bs.flatMap Subtype.val)
  exact row.property _ h

/-- A successful search always returns a genuine element, independently of sorting. -/
def hit (xs : Array ℕ) (key : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n+1, lo, hi =>
    if lo≥hi then false else
    let mid := (lo+hi)/2
    if h : mid<xs.size then
      if xs[mid]==key then true else
      if xs[mid]<key then hit xs key n (mid+1) hi else hit xs key n lo mid
    else false

theorem hit_mem {xs : Array ℕ} {key n lo hi : ℕ} (yes : hit xs key n lo hi=true) : key∈xs := by
  induction n generalizing lo hi with
  | zero => simp [hit] at yes
  | succ n ih =>
    unfold hit at yes
    split at yes
    · contradiction
    dsimp only at yes
    split at yes
    next bound =>
      split at yes
      next found =>
        rw [← beq_iff_eq.mp found]
        exact Array.getElem_mem _
      split at yes <;> exact ih yes
    · contradiction

def contains (xs : Array ℕ) (x : ℕ) := hit xs x (xs.size.log2+2) 0 xs.size

theorem certified {p x : ℕ} (bs : List (Block p)) (yes : contains (collect bs) x=true) : Property p x :=
  mem_collect (hit_mem yes)

end Shifted.AtlasIndex
