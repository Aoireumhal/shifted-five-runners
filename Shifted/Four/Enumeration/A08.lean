module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A08
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,5112,10012,14704,19193,23483,27579,31485,35206,38746,42110,45302,48327,51189,53893,56443,58844,61100,63216,65196,67045,68767,70367,71849,73218,74478,75634,76690,77651,78521,79305,80007,80632,81184,81668,82088,82449,82755,83011,83221,83390,83522,83622,83694,83743,83773,83789,83795]
def tags := (include_str "A08.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 8 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 8<b) (hc : b<c) (hd : c<d) (small : 8+b+c+d<180)
    (prim : Primitive ![8,b,c,d]) : Good ![8,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A08
