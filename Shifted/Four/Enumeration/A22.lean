module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A22
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1892,3656,5296,6817,8223,9519,10709,11798,12790,13690,14502,15231,15881,16457,16963,17404,17784,18108,18380,18605,18787,18931,19041,19122,19178,19214,19234,19243]
def tags := (include_str "A22.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 22 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 22<b) (hc : b<c) (hd : c<d) (small : 22+b+c+d<180)
    (prim : Primitive ![22,b,c,d]) : Good ![22,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A22
