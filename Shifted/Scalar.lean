module
public import Shifted.GridMachine

@[expose] public section
namespace Shifted.GridMachine

/-- The mask words stay in unboxed native registers throughout this loop. -/
def scalar (last : @& Array Mask) : Nat → UInt64 → UInt64 → UInt64 → UInt64 → Bool
  | 0, _, _, pl, ph => pl==0 && ph==0
  | n+1, lo, hi, pl, ph =>
    if pl==0 && ph==0 then true else
    if lo != 0 then
      let k := lo.log2
      if h : k.toNat < last.size then
        let row := last[k.toNat]
        scalar last n (lo &&& ((1<<<k)-1)) hi (pl &&& row.low) (ph &&& row.high)
      else false
    else if hi != 0 then
      let k := hi.log2
      let j := 64+k.toNat
      if h : j < last.size then
        let row := last[j]
        scalar last n lo (hi &&& ((1<<<k)-1)) (pl &&& row.low) (ph &&& row.high)
      else false
    else false

def passesScalar (seed all : Mask) (a b c last : Array Mask) : Bool :=
  a.all fun ma =>
    let ml := seed.low &&& ma.low
    let mh := seed.high &&& ma.high
    b.all fun mb =>
      let nl := ml &&& mb.low
      let nh := mh &&& mb.high
      c.all fun mc => scalar last 128 (nl &&& mc.low) (nh &&& mc.high) all.low all.high

end Shifted.GridMachine
