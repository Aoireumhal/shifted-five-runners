module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A23
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1722,3322,4804,6173,7433,8589,9645,10606,11476,12260,12962,13587,14139,14623,15043,15404,15710,15966,16176,16345,16477,16577,16649,16698,16728,16744,16750]
def tags := (include_str "A23.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 23 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 23<b) (hc : b<c) (hd : c<d) (small : 23+b+c+d<180)
    (prim : Primitive ![23,b,c,d]) : Good ![23,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A23
