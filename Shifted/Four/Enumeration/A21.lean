module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A21
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2070,4006,5812,7493,9053,10497,11829,13054,14176,15200,16130,16971,17727,18403,19003,19532,19994,20394,20736,21025,21265,21461,21617,21738,21828,21892,21934,21959,21971]
def tags := (include_str "A21.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 21 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 21<b) (hc : b<c) (hd : c<d) (small : 21+b+c+d<180)
    (prim : Primitive ![21,b,c,d]) : Good ![21,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A21
