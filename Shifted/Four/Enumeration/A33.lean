module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A33
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,462,862,1204,1493,1733,1929,2085,2206,2296,2360,2402,2427,2439]
def tags := (include_str "A33.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 33 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 33<b) (hc : b<c) (hd : c<d) (small : 33+b+c+d<180)
    (prim : Primitive ![33,b,c,d]) : Good ![33,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A33
