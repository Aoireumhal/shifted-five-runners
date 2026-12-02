module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A25
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1406,2702,3892,4981,5973,6873,7685,8414,9064,9640,10146,10587,10967,11291,11563,11788,11970,12114,12224,12305,12361,12397,12417,12426]
def tags := (include_str "A25.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 25 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 25<b) (hc : b<c) (hd : c<d) (small : 25+b+c+d<180)
    (prim : Primitive ![25,b,c,d]) : Good ![25,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A25
