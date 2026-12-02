module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A19
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2450,4754,6916,8941,10833,12597,14237,15758,17164,18460,19650,20739,21731,22631,23443,24172,24822,25398,25904,26345,26725,27049,27321,27546,27728,27872,27982,28063,28119,28155,28175,28184]
def tags := (include_str "A19.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 19 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 19<b) (hc : b<c) (hd : c<d) (small : 19+b+c+d<180)
    (prim : Primitive ![19,b,c,d]) : Good ![19,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A19
