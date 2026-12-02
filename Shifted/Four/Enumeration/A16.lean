module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A16
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3080,5996,8752,11353,13803,16107,18269,20294,22186,23950,25590,27111,28517,29813,31003,32092,33084,33984,34796,35525,36175,36751,37257,37698,38078,38402,38674,38899,39081,39225,39335,39416,39472,39508,39528,39537]
def tags := (include_str "A16.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 16 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 16<b) (hc : b<c) (hd : c<d) (small : 16+b+c+d<180)
    (prim : Primitive ![16,b,c,d]) : Good ![16,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A16
