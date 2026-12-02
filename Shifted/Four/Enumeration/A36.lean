module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A36
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,240,436,592,713,803,867,909,934,946]
def tags := (include_str "A36.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 36 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 36<b) (hc : b<c) (hd : c<d) (small : 36+b+c+d<180)
    (prim : Primitive ![36,b,c,d]) : Good ![36,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A36
