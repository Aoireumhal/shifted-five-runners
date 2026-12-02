module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A29
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,870,1654,2356,2981,3533,4017,4437,4798,5104,5360,5570,5739,5871,5971,6043,6092,6122,6138,6144]
def tags := (include_str "A29.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 29 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 29<b) (hc : b<c) (hd : c<d) (small : 29+b+c+d<180)
    (prim : Primitive ![29,b,c,d]) : Good ![29,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A29
