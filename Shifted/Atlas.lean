module
public import Shifted.MachineSound

@[expose] public section
namespace Shifted.Atlas
open GridMachine MaskGrid

/-- Each unsigned residue is stored in base 128, least significant coordinate first. -/
def decode (code : ℕ) (i : Fin 5) : ℕ := (code >>> (7*i.val))%128

def cacheTimes (p : ℕ) := ((List.range (p+1)).map (timeTable p)).toArray
def cacheLast (p : ℕ) := ((List.range (p+1)).map (lastTable p)).toArray

def cached (p : ℕ) (ts ls : Array (Array Mask)) (code : ℕ) : Bool :=
  let v := decode code
  if v 0 != 1 || v 1>p || v 2>p || v 3>p || v 4>p then false else
  passesTables (Mask.ofNat (rowMask p 1 0)) (Mask.ofNat (allPhases p))
    ts[v 1]! ts[v 2]! ts[v 3]! ls[v 4]!

def verify (p : ℕ) (rows : List ℕ) : Bool := rows.all (cached p (cacheTimes p) (cacheLast p))

theorem cached_sound {p code : ℕ} (h : cached p (cacheTimes p) (cacheLast p) code=true) :
    decode code 0=1 ∧ passesMachine p (decode code)=true := by
  unfold cached at h
  dsimp only at h
  split at h
  · contradiction
  next guard =>
    simp only [Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq,not_or,not_not,
      not_lt] at guard
    obtain ⟨⟨⟨⟨first,h1⟩,h2⟩,h3⟩,h4⟩ := guard
    refine ⟨first,?_⟩
    have getT (i : Fin 5) (hi : decode code i≤p) : (cacheTimes p)[decode code i]! = timeTable p (decode code i) := by
      have lt : decode code i<p+1 := by omega
      simp [cacheTimes,lt]
    have getL (i : Fin 5) (hi : decode code i≤p) : (cacheLast p)[decode code i]! = lastTable p (decode code i) := by
      have lt : decode code i<p+1 := by omega
      simp [cacheLast,lt]
    simpa only [passesMachine, first,getT 1 h1,getT 2 h2,getT 3 h3,getL 4 h4] using h

theorem grid_of_verified {p code : ℕ} {rows : List ℕ} (hp : 0<p) (bound : p≤128)
    (checked : verify p rows=true) (mem : code∈rows) :
    GridOn (decode code) p (fun _ => True) := by
  obtain ⟨first,pass⟩ := cached_sound (List.all_eq_true.mp checked code mem)
  have unit : Int.ModEq (p:ℤ) ((decode code 0:ℤ)*1) 1 := by rw [first];simp
  apply gridOn_of_normalized _ p 0 _ 1 unit
  intro b z
  obtain ⟨k,hk⟩ := sound_normalized hp (passes_of_machine bound pass) b z
  exact ⟨k,fun i _ => hk i⟩

end Shifted.Atlas
