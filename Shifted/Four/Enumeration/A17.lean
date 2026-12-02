module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A17
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2862,5566,8116,10517,12773,14889,16869,18718,20440,22040,23522,24891,26151,27307,28363,29324,30194,30978,31680,32305,32857,33341,33761,34122,34428,34684,34894,35063,35195,35295,35367,35416,35446,35462,35468]
def tags := (include_str "A17.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 17 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 17<b) (hc : b<c) (hd : c<d) (small : 17+b+c+d<180)
    (prim : Primitive ![17,b,c,d]) : Good ![17,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A17
