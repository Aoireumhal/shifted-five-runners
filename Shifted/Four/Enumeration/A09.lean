module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A09
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,4830,9454,13876,18101,22133,25977,29637,33118,36424,39560,42530,45339,47991,50491,52843,55052,57122,59058,60864,62545,64105,65549,66881,68106,69228,70252,71182,72023,72779,73455,74055,74584,75046,75446,75788,76077,76317,76513,76669,76790,76880,76944,76986,77011,77023]
def tags := (include_str "A09.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 9 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 9<b) (hc : b<c) (hd : c<d) (small : 9+b+c+d<180)
    (prim : Primitive ![9,b,c,d]) : Good ![9,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A09
