module
public import Init.Data.UInt.Bitwise

@[expose] public section
namespace Shifted.Scan

@[specialize] def interval (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, a => if f a then interval f n (a+1) else false

@[inline] def through (lo hi : Nat) (f : Nat → Bool) : Bool := interval f (hi+1-lo) lo

/-- Empty portions of the window cost one machine-word comparison. -/
@[specialize] def bits (f : Nat → Bool) : Nat → UInt64 → Nat → Bool
  | 0, _, _ => true
  | n+1, w, base =>
    if w==0 then true else
    if (w &&& 1) != 0 && !f base then false else bits f n (w>>>1) (base+1)

@[specialize] def windows (lo hi : Nat) (mask : Nat → UInt64) (f : Nat → Bool) : Bool :=
  let count := (hi+64-lo)/64
  interval (fun q => let base := lo+64*q; bits (fun x => x>hi || f x) 64 (mask base) base) count 0

abbrev Gate3 := Nat → Nat → Nat → Nat → UInt64
abbrev Gate4 := Nat → Nat → Nat → Nat → Nat → UInt64
abbrev Terminal := Nat → Nat → Nat → Nat → Nat → Bool

/-- Complete bounded enumeration, one smallest-speed stratum at a time. -/
@[specialize] def stratum (h a : Nat) (dGate : Gate3) (eGate : Gate4) (accept : Terminal) : Bool :=
  through (a+1) ((h-a-6)/4) fun b =>
  through (b+1) ((h-a-b-3)/3) fun c =>
  windows (c+1) ((h-a-b-c-1)/2) (dGate a b c) fun d =>
  windows (d+1) (h-a-b-c-d) (eGate a b c d) (accept a b c d)

end Shifted.Scan
