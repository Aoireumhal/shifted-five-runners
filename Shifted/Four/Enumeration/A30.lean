module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A30
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,756,1432,2032,2561,3023,3423,3765,4054,4294,4490,4646,4767,4857,4921,4963,4988,5000]
def tags := (include_str "A30.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 30 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 30<b) (hc : b<c) (hd : c<d) (small : 30+b+c+d<180)
    (prim : Primitive ![30,b,c,d]) : Good ![30,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A30
