module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A20
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2256,4372,6352,8201,9923,11523,13005,14374,15634,16790,17846,18807,19677,20461,21163,21788,22340,22824,23244,23605,23911,24167,24377,24546,24678,24778,24850,24899,24929,24945,24951]
def tags := (include_str "A20.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 20 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 20<b) (hc : b<c) (hd : c<d) (small : 20+b+c+d<180)
    (prim : Primitive ![20,b,c,d]) : Good ![20,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A20
