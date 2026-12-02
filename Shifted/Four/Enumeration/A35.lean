module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A35
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,306,562,772,941,1073,1173,1245,1294,1324,1340,1346]
def tags := (include_str "A35.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 35 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 35<b) (hc : b<c) (hd : c<d) (small : 35+b+c+d<180)
    (prim : Primitive ![35,b,c,d]) : Good ![35,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A35
