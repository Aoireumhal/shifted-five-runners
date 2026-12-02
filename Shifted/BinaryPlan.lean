module
public import Shifted.ParityLattice

@[expose] public section
namespace Shifted.Chart.Binary
open scoped BigOperators

abbrev Col := Fin 8
abbrev Cols := Fin 5 → Col

def numBit (n : ℕ) (j : ℕ) : ℤ := if n.testBit j then 1 else 0

def dot (a c : Col) : ℤ := (numBit a 0*numBit c 0+numBit a 1*numBit c 1+numBit a 2*numBit c 2)%2

def pack (b : Fin 5 → Bool) : ℕ :=
  (b 0).toNat+2*(b 1).toNat+4*(b 2).toNat+8*(b 3).toNat+16*(b 4).toNat

theorem packed_bits : ∀ (b : Fin 5 → Bool) (i : Fin 5), numBit (pack b) i=bitZ (b i) := by decide
theorem packed_lt : ∀ b : Fin 5 → Bool, pack b<32 := by decide

def effect (C : Cols) (a : Col) : ℕ := pack fun i => dot a (C i)==1

def code (C : Cols) : ℕ := (C 0).val+8*(C 1).val+64*(C 2).val+512*(C 3).val+4096*(C 4).val

def decode (n : ℕ) (i : Fin 5) : Col := ⟨(n / 8^i.val)%8,Nat.mod_lt _ (by decide)⟩

theorem code_lt (C : Cols) : code C<32768 := by
  have := (C 0).isLt;have := (C 1).isLt;have := (C 2).isLt;have := (C 3).isLt;have := (C 4).isLt
  unfold code;omega

theorem decode_code (C : Cols) : decode (code C)=C := by
  funext i
  apply Fin.ext
  have := (C 0).isLt;have := (C 1).isLt;have := (C 2).isLt;have := (C 3).isLt;have := (C 4).isLt
  fin_cases i <;> simp [decode,code] <;> omega

/-- The concrete arithmetic relation between the bit words and their five coordinates. -/
theorem effect_bit (C : Cols) (a : Col) (i : Fin 5) : numBit (effect C a) i = dot a (C i) := by
  rw [effect,packed_bits]
  rcases Int.emod_two_eq_zero_or_one (numBit a 0*numBit (C i) 0+numBit a 1*numBit (C i) 1+
      numBit a 2*numBit (C i) 2) with h|h <;> change dot a (C i)=_ at h <;> simp [h,bitZ]

/-- The local geometry can pin two runners whenever an integral two-by-two minor is odd. -/
def sep (C : Cols) (i j : Fin 5) : Bool :=
  (List.finRange 3).any fun r => (List.finRange 3).any fun s =>
    (numBit (C i) r*numBit (C j) s-numBit (C j) r*numBit (C i) s)%2==1

/-- The complement of the free pair independently attains all eight signs. -/
def free (words : List ℕ) (i j : Fin 5) : Bool :=
  let mask := (1<<<i.val) ||| (1<<<j.val)
  (List.range 32).all fun t => words.any fun w => (w ||| mask)==(t ||| mask)

/-- The two indicated singleton flips can be used independently. -/
def units (words : List ℕ) (i j : Fin 5) : Bool :=
  let mask := (1<<<i.val) ||| (1<<<j.val)
  (List.range 32).all fun t => words.any fun w => w==(t &&& mask)

/-- The encoded certificate gives either a binary dependence, one pinnable
pair, a fan with two possible pinning pairs, or two singleton translations. -/
def valid (C : Cols) (n : ℕ) : Bool :=
  let words := (List.finRange 8).map (effect C)
  let i : Fin 5 := Fin.ofNat 5 ((n/4)%5)
  let j : Fin 5 := Fin.ofNat 5 ((n/20)%5)
  let k : Fin 5 := Fin.ofNat 5 ((n/100)%5)
  match n%4 with
  | 0 => (List.finRange 8).any fun a => a != 0 && effect C a==0
  | 1 => i != j && free words i j && sep C i j
  | 2 => i != j && i != k && free words i j && free words i k && sep C j k
  | _ => i != j && units words i j

end Shifted.Chart.Binary
