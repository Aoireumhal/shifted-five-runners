module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A38
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,132,232,304,353,383,399,405]
def tags := (include_str "A38.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 38 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 38<b) (hc : b<c) (hd : c<d) (small : 38+b+c+d<180)
    (prim : Primitive ![38,b,c,d]) : Good ![38,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A38
