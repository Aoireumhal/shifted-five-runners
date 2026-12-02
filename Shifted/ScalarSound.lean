module
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
public import Shifted.Scalar
public import Shifted.Atlas

@[expose] public section
namespace Shifted.GridMachine

private theorem word_log (w : UInt64) : w.log2.toNat=w.toNat.log2 := rfl

theorem bit_low_log (l h : UInt64) (ne : l≠0) : (⟨l,h⟩ : Mask).bit l.log2.toNat=true := by
  have low : l.toNat ≠ 0 := fun z => ne (UInt64.toNat_inj.mp z)
  rw [word_log]
  have b : l.toNat.log2<64 := (Nat.log2_lt low).mpr l.toNat_lt
  simpa [Mask.bit,b] using Nat.testBit_log2 low

theorem bit_high_log (l h : UInt64) (ne : h≠0) : (⟨l,h⟩ : Mask).bit (64+h.log2.toNat)=true := by
  have high : h.toNat ≠ 0 := fun z => ne (UInt64.toNat_inj.mp z)
  rw [word_log]
  have b : ¬64+h.toNat.log2<64 := by omega
  simpa [Mask.bit,b] using Nat.testBit_log2 high

theorem clears_eq_scalar (last : Array Mask) (n : ℕ) (a b : Mask) :
    clears last n a b=scalar last n a.low a.high b.low b.high := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    obtain ⟨l,h⟩ := a
    obtain ⟨p,q⟩ := b
    by_cases low : l=0
    · by_cases high : h=0
      · simp [clears,scalar,Mask.empty,low,high]
      · subst l
        simp [clears,scalar,Mask.empty,Mask.pick,Mask.consume,high,bit_high_log 0 h high,ih,Mask.inter]
    · have ok := bit_low_log l h low
      simp [clears,scalar,Mask.empty,Mask.pick,Mask.consume,low,ok,ih,Mask.inter]

theorem passes_eq_scalar (seed all : Mask) (a b c last : Array Mask) :
    passesTables seed all a b c last=passesScalar seed all a b c last := by
  simp only [passesTables,passesScalar,clears_eq_scalar,Mask.inter]

end Shifted.GridMachine

namespace Shifted.AtlasScalar
open GridMachine MaskGrid Atlas

def cached (p : ℕ) (ts ls : Array (Array Mask)) (code : ℕ) : Bool :=
  let v := decode code
  if v 0 != 1 || v 1>p || v 2>p || v 3>p || v 4>p then false else
  passesScalar (Mask.ofNat (rowMask p 1 0)) (Mask.ofNat (allPhases p))
    ts[v 1]! ts[v 2]! ts[v 3]! ls[v 4]!

def verify (p : ℕ) (rows : List ℕ) : Bool := rows.all (cached p (cacheTimes p) (cacheLast p))

theorem grid_of_verified {p code : ℕ} {rows : List ℕ} (hp : 0<p) (bound : p≤128)
    (checked : verify p rows=true) (mem : code∈rows) : GridOn (decode code) p (fun _ => True) := by
  apply Atlas.grid_of_verified hp bound (rows:=rows) _ mem
  have eq : Atlas.cached p (cacheTimes p) (cacheLast p) = cached p (cacheTimes p) (cacheLast p) := by
    funext x
    simp only [Atlas.cached,cached,passes_eq_scalar]
  simpa only [verify,Atlas.verify,eq] using checked

end Shifted.AtlasScalar
