module
public import Shifted.NearData.G21
public import Shifted.NearData.G22
public import Shifted.NearData.G23

@[expose] public section
namespace Shifted.CheckedNear
/-- All 47350 concrete rational proximity and projection certificates. -/
def rows : List NearCertificate := G00.rows ++ G01.rows ++ G02.rows ++ G03.rows ++ G04.rows ++ G05.rows ++ G06.rows ++ G07.rows ++ G08.rows ++ G09.rows ++ G10.rows ++ G11.rows ++ G12.rows ++ G13.rows ++ G14.rows ++ G15.rows ++ G16.rows ++ G17.rows ++ G18.rows ++ G19.rows ++ G20.rows ++ G21.rows ++ G22.rows ++ G23.rows
theorem checked : (rows.all (fun c => decide c.Accepts)) = true := by
  simp [rows,G00.checked,G01.checked,G02.checked,G03.checked,G04.checked,G05.checked,G06.checked,G07.checked,G08.checked,G09.checked,G10.checked,G11.checked,G12.checked,G13.checked,G14.checked,G15.checked,G16.checked,G17.checked,G18.checked,G19.checked,G20.checked,G21.checked,G22.checked,G23.checked]
theorem all_good (four : FourSpeed) {c : NearCertificate} (mem : c ∈ rows)
    (mono : StrictMono c.v) (pos : ∀ i, 0<c.v i) : Good c.v := by
  exact c.sound four (of_decide_eq_true (List.all_eq_true.mp checked c mem)) mono pos
end Shifted.CheckedNear
