module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A13
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3782,7382,10804,14053,17133,20049,22805,25406,27856,30160,32322,34347,36239,38003,39643,41164,42570,43866,45056,46145,47137,48037,48849,49578,50228,50804,51310,51751,52131,52455,52727,52952,53134,53278,53388,53469,53525,53561,53581,53590]
def tags := (include_str "A13.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 13 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 13<b) (hc : b<c) (hd : c<d) (small : 13+b+c+d<180)
    (prim : Primitive ![13,b,c,d]) : Good ![13,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A13
