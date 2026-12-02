module
public import Shifted.NearData
public import Shifted.TenData

@[expose] public section
namespace Shifted.Residual

/-- The 47350 general near-plane certificates and the ten explicit quarter-plane cases. -/
def rows : List NearCertificate := CheckedNear.rows ++ LastTen.rows

theorem all_good (four : FourSpeed) {c : NearCertificate} (mem : c ∈ rows)
    (mono : StrictMono c.v) (pos : ∀ i, 0 < c.v i) : Good c.v := by
  rcases List.mem_append.mp mem with near | last
  · exact CheckedNear.all_good four near mono pos
  · exact LastTen.all_good last

end Shifted.Residual
