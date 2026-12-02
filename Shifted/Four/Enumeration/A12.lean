module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A12
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,4032,7876,11536,15017,18323,21459,24429,27238,29890,32390,34742,36951,39021,40957,42763,44444,46004,47448,48780,50005,51127,52151,53081,53922,54678,55354,55954,56483,56945,57345,57687,57976,58216,58412,58568,58689,58779,58843,58885,58910,58922]
def tags := (include_str "A12.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 12 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 12<b) (hc : b<c) (hd : c<d) (small : 12+b+c+d<180)
    (prim : Primitive ![12,b,c,d]) : Good ![12,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A12
