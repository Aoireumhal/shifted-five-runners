module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A06
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,5700,11176,16432,21473,26303,30927,35349,39574,43606,47450,51110,54591,57897,61033,64003,66812,69464,71964,74316,76525,78595,80531,82337,84018,85578,87022,88354,89579,90701,91725,92655,93496,94252,94928,95528,96057,96519,96919,97261,97550,97790,97986,98142,98263,98353,98417,98459,98484,98496]
def tags := (include_str "A06.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 6 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 6<b) (hc : b<c) (hd : c<d) (small : 6+b+c+d<180)
    (prim : Primitive ![6,b,c,d]) : Good ![6,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A06
