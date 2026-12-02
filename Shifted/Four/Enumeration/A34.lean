module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A34
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,380,704,976,1201,1383,1527,1637,1718,1774,1810,1830,1839]
def tags := (include_str "A34.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 34 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 34<b) (hc : b<c) (hd : c<d) (small : 34+b+c+d<180)
    (prim : Primitive ![34,b,c,d]) : Good ![34,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A34
