module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A32
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,552,1036,1456,1817,2123,2379,2589,2758,2890,2990,3062,3111,3141,3157,3163]
def tags := (include_str "A32.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 32 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 32<b) (hc : b<c) (hd : c<d) (small : 32+b+c+d<180)
    (prim : Primitive ![32,b,c,d]) : Good ![32,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A32
