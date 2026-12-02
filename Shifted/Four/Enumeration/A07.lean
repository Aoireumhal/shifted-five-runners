module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A07
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,5402,10586,15556,20317,24873,29229,33389,37358,41140,44740,48162,51411,54491,57407,60163,62764,65214,67518,69680,71705,73597,75361,77001,78522,79928,81224,82414,83503,84495,85395,86207,86936,87586,88162,88668,89109,89489,89813,90085,90310,90492,90636,90746,90827,90883,90919,90939,90948]
def tags := (include_str "A07.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 7 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 7<b) (hc : b<c) (hd : c<d) (small : 7+b+c+d<180)
    (prim : Primitive ![7,b,c,d]) : Good ![7,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A07
