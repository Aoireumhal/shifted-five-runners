module
public import Shifted.MaskGrid

@[expose] public section
namespace Shifted.MaskGrid

/-- For a fixed time, the set of phases of the last runner which block it. -/
def badPhases (p w t : ℕ) : ℕ :=
  (BitVec.ofBoolListLE ((List.range p).map (fun b => decide (3*((w*t+b)%p)<p)))).toNat

def transposed (p w : ℕ) : List (ℕ × ℕ) := (List.range p).map fun k => (k,badPhases p w k)

theorem bit_badPhases {p w t b : ℕ} (hb : b<p) :
    (badPhases p w t).testBit b = true ↔ 3*((w*t+b)%p)<p := by
  change (BitVec.ofBoolListLE _).getLsbD b=true ↔ _
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
  simp [hb]

/-- A current last-runner phase survives iff each previously seen available
time is blocked by it. An empty mask certifies all last-runner phases. -/
def clears (need : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], choices => choices==0
  | (t,blocked)::rest, choices =>
    if choices==0 then true
    else if need.testBit t then clears need rest (choices &&& blocked)
    else clears need rest choices

theorem clears_sound {need b : ℕ} {rows : List (ℕ × ℕ)} {choices : ℕ}
    (h : clears need rows choices = true) (live : choices.testBit b=true) :
    ∃ r ∈ rows, need.testBit r.1=true ∧ r.2.testBit b=false := by
  induction rows generalizing choices with
  | nil =>
    have zero : choices=0 := by simpa [clears] using h
    simp [zero] at live
  | cons z zs ih =>
    rcases z with ⟨t,blocked⟩
    have ne : choices≠0 := by intro zero;simp [zero] at live
    by_cases good : need.testBit t=true
    · by_cases block : blocked.testBit b=true
      · have h' : clears need zs (choices &&& blocked)=true := by simpa [clears,ne,good] using h
        obtain ⟨r,mem,avail,free⟩ := ih h' (by simp [live,block])
        exact ⟨r,List.mem_cons_of_mem _ mem,avail,free⟩
      · exact ⟨(t,blocked),List.mem_cons_self,good,Bool.eq_false_iff.mpr block⟩
    · have h' : clears need zs choices=true := by simpa [clears,ne,good] using h
      obtain ⟨r,mem,avail,free⟩ := ih h' live
      exact ⟨r,List.mem_cons_of_mem _ mem,avail,free⟩

def allPhases (p : ℕ) : ℕ := (BitVec.allOnes p).toNat

def phaseBlock (first : ℕ) (last : List (ℕ × ℕ)) (all : ℕ) (bs cs : List ℕ) (a : ℕ) : Bool :=
  bs.all fun b => cs.all fun c => clears (first &&& a &&& b &&& c) last all

def passesFast (p : ℕ) (v : Fin 5 → ℕ) : Bool :=
  (table p (v 1)).all (phaseBlock (rowMask p (v 0) 0) (transposed p (v 4)) (allPhases p)
    (table p (v 2)) (table p (v 3)))

theorem passes_of_fast {v : Fin 5 → ℕ} {p : ℕ} (fast : passesFast p v=true) : passes p v=true := by
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  apply List.all_eq_true.mpr
  intro c hc
  apply List.all_eq_true.mpr
  intro d hd
  have part0 := List.all_eq_true.mp fast a ha
  have part1 := List.all_eq_true.mp part0 b hb
  have part2 := List.all_eq_true.mp part1 c hc
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hd
  have jp := List.mem_range.mp hj
  have live : (allPhases p).testBit j=true := by
    change (BitVec.allOnes p).getLsbD j=true
    simp [jp]
  obtain ⟨r,mem,old,free⟩ := clears_sound part2 live
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp mem
  have hit : (rowMask p (v 4) j).testBit t=true := by
    have ht := (bit_rowMask.mp (show (rowMask p (v 0) 0).testBit t=true from
      (by simpa [Nat.testBit_and] using old : ((((rowMask p (v 0) 0).testBit t=true ∧ a.testBit t=true)
        ∧ b.testBit t=true) ∧ c.testBit t=true)).1.1.1)).1
    apply bit_rowMask.mpr
    refine ⟨ht,le_of_not_gt (fun bad => ?_)⟩
    have absurd := (bit_badPhases jp).mpr bad
    exact Bool.noConfusion (absurd.symm.trans free)
  apply bne_iff_ne.mpr
  intro zero
  have bits := congrArg (fun n : ℕ => n.testBit t) zero
  simp only [Nat.testBit_and] at old
  simp [Nat.testBit_and,old,hit] at bits

end Shifted.MaskGrid
