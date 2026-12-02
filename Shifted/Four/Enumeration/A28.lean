module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A28
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,992,1892,2704,3433,4083,4659,5165,5606,5986,6310,6582,6807,6989,7133,7243,7324,7380,7416,7436,7445]
def tags := (include_str "A28.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 28 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 28<b) (hc : b<c) (hd : c<d) (small : 28+b+c+d<180)
    (prim : Primitive ![28,b,c,d]) : Good ![28,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A28
