module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A05
def offsets : Array ℕ := #[0,0,0,0,0,0,0,6006,11782,17332,22661,27773,32673,37365,41854,46144,50240,54146,57867,61407,64771,67963,70988,73850,76554,79104,81505,83761,85877,87857,89706,91428,93028,94510,95879,97139,98295,99351,100312,101182,101966,102668,103293,103845,104329,104749,105110,105416,105672,105882,106051,106183,106283,106355,106404,106434,106450,106456]
def tags := (include_str "A05.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 5 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 5<b) (hc : b<c) (hd : c<d) (small : 5+b+c+d<180)
    (prim : Primitive ![5,b,c,d]) : Good ![5,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A05
