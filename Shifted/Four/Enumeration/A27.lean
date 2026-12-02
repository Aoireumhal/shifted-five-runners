module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A27
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1122,2146,3076,3917,4673,5349,5949,6478,6940,7340,7682,7971,8211,8407,8563,8684,8774,8838,8880,8905,8917]
def tags := (include_str "A27.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 27 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 27<b) (hc : b<c) (hd : c<d) (small : 27+b+c+d<180)
    (prim : Primitive ![27,b,c,d]) : Good ![27,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A27
