module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A14
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3540,6904,10096,13121,15983,18687,21237,23638,25894,28010,29990,31839,33561,35161,36643,38012,39272,40428,41484,42445,43315,44099,44801,45426,45978,46462,46882,47243,47549,47805,48015,48184,48316,48416,48488,48537,48567,48583,48589]
def tags := (include_str "A14.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 14 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 14<b) (hc : b<c) (hd : c<d) (small : 14+b+c+d<180)
    (prim : Primitive ![14,b,c,d]) : Good ![14,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A14
