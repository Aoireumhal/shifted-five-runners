module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A37
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,182,326,436,517,573,609,629,638]
def tags := (include_str "A37.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 37 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 37<b) (hc : b<c) (hd : c<d) (small : 37+b+c+d<180)
    (prim : Primitive ![37,b,c,d]) : Good ![37,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A37
