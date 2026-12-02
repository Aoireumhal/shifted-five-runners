module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A02
def offsets : Array ℕ := #[0,0,0,0,6972,13696,20176,26417,32423,38199,43749,49078,54190,59090,63782,68271,72561,76657,80563,84284,87824,91188,94380,97405,100267,102971,105521,107922,110178,112294,114274,116123,117845,119445,120927,122296,123556,124712,125768,126729,127599,128383,129085,129710,130262,130746,131166,131527,131833,132089,132299,132468,132600,132700,132772,132821,132851,132867,132873]
def tags := (include_str "A02.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 2 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 2<b) (hc : b<c) (hd : c<d) (small : 2+b+c+d<180)
    (prim : Primitive ![2,b,c,d]) : Good ![2,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A02
