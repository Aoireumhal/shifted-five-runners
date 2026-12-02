module
public import Shifted.Cofactor

@[expose] public section
namespace Shifted.Chart
noncomputable section
open Set Submodule Module MeasureTheory
open scoped BigOperators Pointwise

def realShadowMap (v : Fin 5 → ℕ) : (Fin 5 → ℝ) →ₗ[ℝ] Space where
  toFun d := realShadow v d
  map_add' x y := by ext i; dsimp [realShadow,project];ring
  map_smul' r x := by ext i; dsimp [realShadow,project];ring

def mainRow (v : Fin 5 → ℕ) : Fin 5 → ℤ := fun i => (v i:ℤ)
def allRows {n : ℕ} (v : Fin 5 → ℕ) (u : Fin n → Fin 5 → ℤ) :
    Matrix (Fin (n+1)) (Fin 5) ℤ := Matrix.of (Fin.cons (mainRow v) u)

theorem rows_cast {n : ℕ} (v : Fin 5 → ℕ) (u : Fin n → Fin 5 → ℤ) :
    (fun k => castRow (allRows v u k)) = Fin.cons (castRow (mainRow v)) (fun i => castRow (u i)) := by
  funext k
  refine Fin.cases ?_ (fun i => ?_) k <;> ext j <;> simp [allRows,castRow]

theorem independent_rows {n : ℕ} {v : Fin 5 → ℕ} {u : Fin n → Fin 5 → ℤ} (hq : 0<lastSpeed v)
    (ind : LinearIndependent ℝ (fun j => shadow v (u j))) :
    LinearIndependent ℝ (fun j => castRow (allRows v u j)) := by
  rw [rows_cast,linearIndependent_finCons]
  have comp : (realShadowMap v) ∘ (fun j => castRow (u j)) = fun j => shadow v (u j) := rfl
  have vanish : realShadowMap v (castRow (mainRow v)) = 0 := by
    ext i
    have nonzero : (lastSpeed v:ℝ)≠0 := by exact_mod_cast hq.ne'
    change (v i.castSucc:ℝ)-(v i.castSucc:ℝ)/(lastSpeed v:ℝ)*(lastSpeed v:ℝ)=0
    simp [nonzero]
  refine ⟨LinearIndependent.of_comp (realShadowMap v) (comp ▸ ind),?_⟩
  intro mem
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp mem
  have mapped := congrArg (realShadowMap v) ha
  rw [map_sum,vanish] at mapped
  simp only [map_smul] at mapped
  have zeros := Fintype.linearIndependent_iff.mp ind a mapped
  have zero : castRow (mainRow v)=0 := by simpa [zeros] using ha.symm
  have last := congrFun zero (Fin.last 4)
  change (lastSpeed v:ℝ)=0 at last
  exact (by exact_mod_cast hq.ne' : (lastSpeed v:ℝ)≠0) last

theorem clearance_three {v : Fin 5 → ℕ} (mono : StrictMono v) (pos : ∀ i, 0<v i)
    {u : Fin 3 → Fin 5 → ℤ} (ind : LinearIndependent ℝ (fun j => shadow v (u j))) :
    Clearance v u (1/3) := by
  let A := allRows v u
  have rows := independent_rows (v:=v) (pos (Fin.last 4)) ind
  obtain ⟨h,b,bez,annihilator⟩ := primitive_annihilator A rows
  have ne : h≠0 := by intro z;simp [z] at bez
  have hasMain : castRow (mainRow v) ∈ span ℝ (Set.range (fun k => castRow (A k))) := by
    apply Submodule.subset_span
    exact ⟨0,by ext j;simp [A,allRows,castRow]⟩
  have mainZero := (annihilator _).mpr hasMain
  have rel : (∑ i, h i*(v i:ℤ))=0 := by
    change (∑ i, (h i:ℝ)*((v i:ℤ):ℝ))=0 at mainZero
    exact_mod_cast mainZero
  have mass := normal_mass mono pos ne rel
  intro s
  obtain ⟨d,hd,safe⟩ := target_in_hyperplane h b bez mass s
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp ((annihilator d).mp hd)
  refine ⟨c 0,fun j => c j.succ,fun i => ?_⟩
  have eq := congrFun hc i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at eq
  rw [Fin.sum_univ_succ] at eq
  simp only [A,
    allRows,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,castRow,mainRow,Int.cast_natCast] at eq
  convert safe i using 1
  linarith only [eq]

end
end Shifted.Chart
