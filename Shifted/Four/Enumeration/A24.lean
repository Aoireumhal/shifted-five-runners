module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A24
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1560,3004,4336,5561,6683,7707,8637,9478,10234,10910,11510,12039,12501,12901,13243,13532,13772,13968,14124,14245,14335,14399,14441,14466,14478]
def tags := (include_str "A24.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 24 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 24<b) (hc : b<c) (hd : c<d) (small : 24+b+c+d<180)
    (prim : Primitive ![24,b,c,d]) : Good ![24,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A24
