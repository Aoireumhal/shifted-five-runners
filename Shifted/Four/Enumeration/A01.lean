module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A01
def offsets : Array ℕ := #[0,0,0,7310,14366,21172,27733,34053,40137,45989,51614,57016,62200,67170,71931,76487,80843,85003,88972,92754,96354,99776,103025,106105,109021,111777,114378,116828,119132,121294,123319,125211,126975,128615,130136,131542,132838,134028,135117,136109,137009,137821,138550,139200,139776,140282,140723,141103,141427,141699,141924,142106,142250,142360,142441,142497,142533,142553,142562]
def tags := (include_str "A01.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 1 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 1<b) (hc : b<c) (hd : c<d) (small : 1+b+c+d<180)
    (prim : Primitive ![1,b,c,d]) : Good ![1,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A01
