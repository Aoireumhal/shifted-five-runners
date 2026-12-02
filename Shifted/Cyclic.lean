module
public import Shifted.Tabulation

@[expose] public section
namespace Shifted.Scan
open Shape

def firstThree (q a b c : ℕ) := a+(q+1)*(b+(q+1)*c)

def raw (T : Array ℕ) (a b c d : ℕ) : ℕ :=
  let x := quartet a b c d 0
  reduced T x.a x.b x.c x.d

def verifiesPrefix (p : ℕ) (T D : Array ℕ) : Bool :=
  let q := p/2
  through 0 q fun a => through 0 q fun b => through 0 q fun c =>
    let mask := D[firstThree q a b c]?.getD 0
    through 0 q fun d => raw T a b c d == 0 || mask.testBit d

theorem prefix_bit {p : ℕ} {T D : Array ℕ} (ok : verifiesPrefix p T D=true)
    (a b c d : ℕ) (nz : maskFor p T a b c d≠0) :
    (D[firstThree (p/2) (unsigned p a) (unsigned p b) (unsigned p c)]?.getD 0).testBit (unsigned p d)=true := by
  have ha := through_sound ok (Nat.zero_le _) (unsigned_half p a)
  have hb := through_sound ha (Nat.zero_le _) (unsigned_half p b)
  have hc := through_sound hb (Nat.zero_le _) (unsigned_half p c)
  have hd := through_sound hc (Nat.zero_le _) (unsigned_half p d)
  change raw T (unsigned p a) (unsigned p b) (unsigned p c) (unsigned p d) ≠ 0 at nz
  simpa [nz] using hd

/-- Enough copies of a periodic unsigned mask for every 64-consecutive-time query. -/
def periodic (p flags : ℕ) : ℕ :=
  (BitVec.ofBoolListLE ((List.range (p+64)).map (fun j => flags.testBit (unsigned p j)))).toNat

def cycle (p flags : ℕ) : Array UInt64 :=
  let full := periodic p flags
  ((List.range p).map (fun r => (full >>> r).toUInt64)).toArray

theorem cycle_support {p flags base k : ℕ} (hp : 0<p) (lo : base≤k) (hi : k<base+64)
    (yes : flags.testBit (unsigned p k)=true) :
    ((cycle p flags)[base%p]?.getD 0).toNat.testBit (k-base)=true := by
  have r := Nat.mod_lt base hp
  have j : base%p+(k-base)<p+64 := by omega
  have eq : (base%p+(k-base))%p=k%p := by
    rw [Nat.mod_add_mod,Nat.add_sub_of_le lo]
  have sign : unsigned p (base%p+(k-base))=unsigned p k := by simp [unsigned,eq]
  have bit : (periodic p flags).testBit (base%p+(k-base))=true := by
    change (BitVec.ofBoolListLE _).getLsbD _=true
    rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
    simpa [j,sign] using yes
  have within : k-base<64 := by omega
  have get : (cycle p flags)[base%p]?.getD 0=(periodic p flags >>> (base%p)).toUInt64 := by simp [cycle,r]
  rw [get]
  change ((periodic p flags >>> (base%p)) % 2^64).testBit (k-base)=true
  rw [Nat.testBit_mod_two_pow]
  simpa [within,Nat.testBit_shiftRight] using bit

structure WindowTable where
  ids : Array ℕ
  dictionary : Array (Array UInt64)

def Compressed.windows (c : Compressed) (p : ℕ) : WindowTable :=
  ⟨((List.range c.size).map c.id).toArray,c.dictionary.map (cycle p)⟩

def WindowTable.atRow (D : WindowTable) (idx : ℕ) : Array UInt64 :=
  ((D.ids[idx]?).bind (fun id => D.dictionary[id]?)).getD #[]

theorem expanded_window {p : ℕ} (hp : 0<p) (c : Compressed) {idx base k : ℕ}
    (lo : base≤k) (hi : k<base+64) (bit : ((c.expand[idx]?).getD 0).testBit (unsigned p k)=true) :
    (((c.windows p).atRow idx)[base%p]?.getD 0).toNat.testBit (k-base)=true := by
  by_cases inside : idx<c.size
  · have real : (c.get idx).testBit (unsigned p k)=true := by simpa [Compressed.expand,inside] using bit
    by_cases di : c.id idx<c.dictionary.size
    · simpa [Compressed.windows,WindowTable.atRow,inside,di,Compressed.get] using cycle_support hp lo hi real
    · have notin : c.dictionary[c.id idx]?=none := Array.getElem?_eq_none_iff.mpr (by omega)
      simp [Compressed.get,notin] at real
  · simp [Compressed.expand,inside] at bit

end Shifted.Scan
