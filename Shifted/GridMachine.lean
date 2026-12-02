module
public import Init.Data.UInt.Log2
public import Init.Data.Array.Lemmas

@[expose] public section
namespace Shifted.GridMachine

/-- A 128-bit time mask. All census moduli are below 128. -/
structure Mask where
  low : UInt64
  high : UInt64
  deriving Inhabited, BEq

@[inline] def Mask.ofNat (n : Nat) : Mask := ⟨n.toUInt64,(n >>> 64).toUInt64⟩
@[inline] def Mask.inter (a b : Mask) : Mask := ⟨a.low &&& b.low,a.high &&& b.high⟩
@[inline] def Mask.bit (a : Mask) (k : Nat) : Bool :=
  if k<64 then a.low.toNat.testBit k else a.high.toNat.testBit (k-64)
@[inline] def Mask.empty (a : Mask) : Bool := a.low==0 && a.high==0

@[inline] def Mask.pick (a : Mask) : Nat :=
  if a.low != 0 then a.low.log2.toNat else 64+a.high.log2.toNat

@[inline] def Mask.consume (a : Mask) : Mask :=
  if a.low != 0 then ⟨a.low &&& ((1 <<< a.low.log2)-1),a.high⟩
  else ⟨a.low,a.high &&& ((1 <<< a.high.log2)-1)⟩

/-- Select a currently free time using machine-word log2. Mark only that
time as consumed. A failed bound, unavailable bit or exhausted fuel
conservatively reports failure. -/
def clears (last : Array Mask) : Nat → Mask → Mask → Bool
  | 0, _, choices => choices.empty
  | n+1, need, choices =>
    if choices.empty then true else
    if need.empty then false else
    let k := need.pick
    if h : k<last.size then
      if !need.bit k then false else
      clears last n need.consume (choices.inter last[k])
    else false

/-- The prepared tables contain good-time masks for the four runners and
forbidden last-phase masks indexed by time for the fifth. -/
def passesTables (seed all : Mask) (a b c last : Array Mask) : Bool :=
  a.all fun ma =>
    let one := seed.inter ma
    b.all fun mb =>
      let two := one.inter mb
      c.all fun mc => clears last 128 (two.inter mc) all

end Shifted.GridMachine
