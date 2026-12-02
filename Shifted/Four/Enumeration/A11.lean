module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A11
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,4290,8386,12292,16013,19553,22917,26109,29134,31996,34700,37250,39651,41907,44023,46003,47852,49574,51174,52656,54025,55285,56441,57497,58458,59328,60112,60814,61439,61991,62475,62895,63256,63562,63818,64028,64197,64329,64429,64501,64550,64580,64596,64602]
def tags := (include_str "A11.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 11 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 11<b) (hc : b<c) (hd : c<d) (small : 11+b+c+d<180)
    (prim : Primitive ![11,b,c,d]) : Good ![11,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A11
