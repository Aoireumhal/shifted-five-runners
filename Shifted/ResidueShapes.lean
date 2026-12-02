module
public import Shifted.AtlasIndex

@[expose] public section
namespace Shifted.Shape

/-- Unsigned representative of an integral residue. -/
def unsigned (p x : ℕ) := min (x%p) (p-x%p)

theorem signed_mod {p a b : ℕ} (hp : 0<p) (same : unsigned p a=unsigned p b) :
    Int.ModEq (p:ℤ) (a:ℤ) b ∨ Int.ModEq (p:ℤ) (a:ℤ) (-(b:ℤ)) := by
  have ar := Nat.mod_lt a hp
  have br := Nat.mod_lt b hp
  have alt : a%p=b%p ∨ a%p+b%p=p := by
    unfold unsigned at same
    rcases le_total (a%p) (p-a%p) with l|l <;> rcases le_total (b%p) (p-b%p) with h|h <;> omega
  have mod (x : ℕ) : Int.ModEq (p:ℤ) (x:ℤ) ((x%p:ℕ):ℤ) := by simp [Int.ModEq]
  rcases alt with eq|eq
  · exact Or.inl ((mod a).trans (eq ▸ (mod b).symm))
  · have middle : Int.ModEq (p:ℤ) ((a%p:ℕ):ℤ) (-((b%p:ℕ):ℤ)) := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-1,?_⟩
      have h : ((a%p:ℕ):ℤ)+((b%p:ℕ):ℤ)=(p:ℤ) := by exact_mod_cast eq
      linarith
    exact Or.inr ((mod a).trans (middle.trans (mod b).symm.neg))

theorem signed_scale {p t m v w : ℕ} (hp : 0<p) (inv : Int.ModEq (p:ℤ) ((m:ℤ)*t) 1)
    (same : unsigned p v=unsigned p (t*w)) :
    Int.ModEq (p:ℤ) (w:ℤ) ((m:ℤ)*v) ∨ Int.ModEq (p:ℤ) (w:ℤ) (-((m:ℤ)*v)) := by
  have id := inv.mul_right (w:ℤ)
  simp only [one_mul,mul_assoc] at id
  rcases signed_mod hp same with h|h
  · left
    simpa only [Nat.cast_mul] using id.symm.trans (h.mul_left (m:ℤ)).symm
  · right
    have he := (h.mul_left (m:ℤ)).neg
    simp only [Nat.cast_mul,mul_neg,neg_neg] at he
    exact id.symm.trans he.symm

def sameOrbit (p : ℕ) (v x : Fin 5 → ℕ) : Prop :=
  ∃ e : Fin 5 ≃ Fin 5, ∀ i, unsigned p (v (e i))=x i

def Works (p : ℕ) (x : Fin 5 → ℕ) : Prop := ∀ v : Fin 5 → ℕ,
  StrictMono v → (∀ i,0<v i) → (∃ i, ¬p ∣ v i) → sameOrbit p v x → Good v

theorem of_positive (four : FourSpeed) {p t m : ℕ} (hp : 0<p) (inv : Int.ModEq (p:ℤ) ((m:ℤ)*t) 1)
    {w : Fin 5 → ℕ} (grid : GridOn w p (fun i => w i≠0)) : Works p (fun i => unsigned p (t*w i)) := by
  rintro v mono pos ⟨o,ho⟩ ⟨e,eq⟩
  let sel (i : Fin 5) := ¬p∣v (e i)
  have active (i) (hi : sel i) : w i≠0 := by
    intro z
    have h := eq i
    simp [z,unsigned] at h
    have range := Nat.mod_lt (v (e i)) hp
    exact hi (Nat.dvd_of_mod_eq_zero (by omega))
  have reduced : GridOn w p sel := fun b => (grid b).imp (fun _ h i hi => h i (active i hi))
  have perm := gridOn_of_signed_scale hp (fun i => v (e i)) w sel m (fun i _ => signed_scale hp inv (eq i)) reduced
  exact good_of_zero_residues four hp mono pos o ho (gridOn_of_reindex v (fun i => ¬p ∣ v i) e perm)

theorem of_duplicate {p t m : ℕ} (hp : 0<p) (inv : Int.ModEq (p:ℤ) ((m:ℤ)*t) 1)
    (w : Fin 5 → ℕ) (o j : Fin 5) (ne : j≠o) (active : ∀ i, i≠o → w i≠0)
    (grid : GridOn w p (fun i => w i≠0)) :
    Works p (fun i => if i=o then unsigned p (t*w j) else unsigned p (t*w i)) := by
  rintro v mono pos _ ⟨e,eq⟩
  let sel (i : Fin 5) := e i≠e o
  have reduce : GridOn w p sel := fun b => (grid b).imp (fun _ h i hi => h i (active i (fun z => hi (congrArg e z))))
  have signed (i : Fin 5) (hi : sel i) := signed_scale hp inv (by simpa [show i≠o from fun z => hi (congrArg e z)] using eq i)
  have perm := gridOn_of_signed_scale hp (fun i => v (e i)) w sel m (fun i hi => signed i hi) reduce
  have whole := gridOn_of_reindex v (fun i => i≠e o) e perm
  have ey : unsigned p (v (e o))=unsigned p (v (e j)) := by simpa [ne] using (eq o).trans (by simpa [ne] using (eq j).symm)
  have jne : e j ≠ e o := e.injective.ne ne
  rcases signed_mod hp ey with plus|minus
  · have diff : (v (e o):ℤ) ≠ v (e j) := by exact_mod_cast (mono.injective.ne jne.symm)
    have d := Int.modEq_iff_dvd.mp plus.symm
    apply good_of_aligned_pair hp (e o) (e j) 1 (Or.inl rfl) _ _ jne whole
    · simpa using sub_ne_zero.mpr diff
    · simpa using d
  · have d := Int.modEq_iff_dvd.mp minus.symm
    apply good_of_aligned_pair hp (e o) (e j) (-1) (Or.inr rfl) _ _ jne whole
    · have h : 0<(v (e o):ℤ) := by exact_mod_cast pos _
      have h' : 0<(v (e j):ℤ) := by exact_mod_cast pos _
      omega
    · simpa using d

end Shifted.Shape
