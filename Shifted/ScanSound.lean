module
public import Shifted.ScanMachine
public import Shifted.ResidueShapes

@[expose] public section
namespace Shifted.Scan

theorem interval_sound {f : ℕ → Bool} {a n k : ℕ} (ok : interval f n a=true)
    (lo : a≤k) (hi : k<a+n) : f k=true := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    simp only [interval] at ok
    split at ok
    next yes =>
      by_cases eq : a=k
      · simpa [eq] using yes
      · exact ih ok (by omega) (by omega)
    · contradiction

theorem through_sound {f : ℕ → Bool} {lo hi k : ℕ} (ok : through lo hi f=true)
    (kl : lo≤k) (kh : k≤hi) : f k=true := interval_sound ok kl (by omega)

theorem bits_sound {f : ℕ → Bool} {base n k : ℕ} {w : UInt64} (ok : bits f n w base=true)
    (hk : k<n) (on : w.toNat.testBit k=true) : f (base+k)=true := by
  induction n generalizing base k w with
  | zero => omega
  | succ n ih =>
    have wne : w≠0 := by intro eq;simp [eq] at on
    simp only [bits,beq_iff_eq,wne,ite_false] at ok
    split at ok
    · contradiction
    next good =>
      cases k with
      | zero =>
        have bit0 : w &&& 1≠0 := by
          intro z
          have r := congrArg UInt64.toNat z
          simp at r
          simp [r] at on
        simpa [bit0] using good
      | succ k =>
        have sub : (w >>> 1).toNat.testBit k=true := by
          simpa [UInt64.toNat_shiftRight,Nat.testBit_shiftRight,Nat.add_comm] using on
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih ok (by omega : k<n) sub

theorem windows_sound {f : ℕ → Bool} {mask : ℕ → UInt64} {lo hi k : ℕ} (ok : windows lo hi mask f=true)
    (lb : lo≤k) (ub : k≤hi) (admit : ∀ base, base≤k → k<base+64 → (mask base).toNat.testBit (k-base)=true) : f k=true := by
  let q := (k-lo)/64
  let base := lo+64*q
  have lb' : base≤k := by dsimp [base,q];omega
  have ub' : k<base+64 := by dsimp [base,q];omega
  have block := interval_sound ok (Nat.zero_le q) (by dsimp [q];omega)
  have bit := bits_sound block (show k-base<64 by omega) (admit _ lb' ub')
  have eq : lo+64*q+(k-base)=k := by dsimp [base] at *; omega
  simpa [eq,show ¬k>hi by omega] using bit

theorem stratum_sound {h a b c d e : ℕ} {dGate : Gate3} {eGate : Gate4} {accept : Terminal}
    (ok : stratum h a dGate eGate accept=true) (ab : a<b) (bc : b<c) (cd : c<d) (de : d<e)
    (bound : a+b+c+d+e≤h)
    (four : ∀ base, base≤d → d<base+64 → (dGate a b c base).toNat.testBit (d-base)=true)
    (five : ∀ base, base≤e → e<base+64 → (eGate a b c d base).toNat.testBit (e-base)=true) :
    accept a b c d e=true := by
  have b' := through_sound ok (show a+1≤b by omega) (by omega)
  have c' := through_sound b' (show b+1≤c by omega) (by omega)
  have d' := windows_sound c' (show c+1≤d by omega) (by omega) four
  exact windows_sound d' (by omega) (by omega) five

end Shifted.Scan
