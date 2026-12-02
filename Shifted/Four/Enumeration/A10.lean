module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A10
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,4556,8912,13072,17041,20823,24423,27845,31094,34174,37090,39846,42447,44897,47201,49363,51388,53280,55044,56684,58205,59611,60907,62097,63186,64178,65078,65890,66619,67269,67845,68351,68792,69172,69496,69768,69993,70175,70319,70429,70510,70566,70602,70622,70631]
def tags := (include_str "A10.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 10 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 10<b) (hc : b<c) (hd : c<d) (small : 10+b+c+d<180)
    (prim : Primitive ![10,b,c,d]) : Good ![10,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A10
