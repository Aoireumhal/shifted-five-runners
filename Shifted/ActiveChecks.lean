module
public import Shifted.ScalarSound
public import Shifted.AtlasIndex

@[expose] public section
namespace Shifted.ActiveAtlas
open GridMachine MaskGrid Atlas

def cacheT (p : ℕ) := ((List.range (p+1)).map (times p)).toArray
def cacheL (p : ℕ) := ((List.range (p+1)).map (last p)).toArray

def cached (p : ℕ) (ts ls : Array (Array Mask)) (code : ℕ) : Bool :=
  let v := decode code
  if v 0 != 1 || v 1>p || v 2>p || v 3>p || v 4>p then false else
  passesScalar (Mask.ofNat (rowMask p 1 0)) (Mask.ofNat (allPhases p))
    ts[v 1]! ts[v 2]! ts[v 3]! ls[v 4]!

def verify (p : ℕ) (rows : List ℕ) : Bool := rows.all (cached p (cacheT p) (cacheL p))

theorem grid_of_verified {p code : ℕ} {rows : List ℕ} (hp : 0<p) (bound : p≤128)
    (checked : verify p rows=true) (mem : code∈rows) : AtlasIndex.Property p code := by
  have h := List.all_eq_true.mp checked code mem
  unfold cached at h
  dsimp only at h
  split at h
  · contradiction
  next guard =>
    simp only [Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq,not_or,not_not,not_lt] at guard
    obtain ⟨⟨⟨⟨first,h1⟩,h2⟩,h3⟩,h4⟩ := guard
    apply sound hp bound _ first
    have getT (i : Fin 5) (hi : decode code i≤p) : (cacheT p)[decode code i]! = times p (decode code i) := by
      have lt : decode code i<p+1 := by omega
      simp [cacheT,lt]
    have getL (i : Fin 5) (hi : decode code i≤p) : (cacheL p)[decode code i]! = last p (decode code i) := by
      have lt : decode code i<p+1 := by omega
      simp [cacheL,lt]
    simpa only [passes,passes_eq_scalar,first,getT 1 h1,getT 2 h2,getT 3 h3,getL 4 h4] using h

end Shifted.ActiveAtlas
