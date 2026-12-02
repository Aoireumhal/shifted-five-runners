module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A31
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,650,1226,1732,2173,2553,2877,3149,3374,3556,3700,3810,3891,3947,3983,4003,4012]
def tags := (include_str "A31.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 31 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 31<b) (hc : b<c) (hd : c<d) (small : 31+b+c+d<180)
    (prim : Primitive ![31,b,c,d]) : Good ![31,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A31
