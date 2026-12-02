module
public import Shifted.GridMachine
public import Shifted.FastGrid

@[expose] public section
namespace Shifted.GridMachine
open MaskGrid

theorem bit_ofNat {n k : ℕ} (hk : k<128) : (Mask.ofNat n).bit k = n.testBit k := by
  by_cases low : k<64
  · change (if k<64 then _ else _)=_
    rw [ite_eq_left low]
    change (n % (2^64)).testBit k = _
    rw [Nat.testBit_mod_two_pow n 64 k]
    simp [low]
  · have lt : k-64<64 := by omega
    have sum : 64+(k-64)=k := by omega
    change (if k<64 then _ else _)=_
    rw [ite_eq_right low]
    change ((n >>> 64) % (2^64)).testBit (k-64) = _
    rw [Nat.testBit_mod_two_pow (n >>> 64) 64 (k-64)]
    simp [lt,sum]

theorem bit_inter (a b : Mask) (k : ℕ) : (a.inter b).bit k = (a.bit k && b.bit k) := by
  by_cases low : k<64 <;> simp [Mask.inter,Mask.bit,low,UInt64.toNat_and,Nat.testBit_and]

theorem bit_of_empty {a : Mask} (empty : a.empty=true) (k : ℕ) : a.bit k = false := by
  have zero : a.low=0 ∧ a.high=0 := by simpa [Mask.empty] using empty
  by_cases low : k<64 <;> simp [Mask.bit,low,zero]

theorem bit_shrink_low {a : Mask} {w : UInt64} {t : ℕ}
    (h : (⟨a.low &&& w,a.high⟩:Mask).bit t=true) : a.bit t=true := by
  by_cases low : t<64
  · simpa [Mask.bit,low] using ((by simpa [Mask.bit,low] using h : a.low.toNat.testBit t=true ∧ w.toNat.testBit t=true)).1
  · simpa [Mask.bit,low] using h

theorem bit_shrink_high {a : Mask} {w : UInt64} {t : ℕ}
    (h : (⟨a.low,a.high &&& w⟩:Mask).bit t=true) : a.bit t=true := by
  by_cases low : t<64
  · simpa [Mask.bit,low] using h
  · simpa [Mask.bit,low] using ((by simpa [Mask.bit,low] using h :
      a.high.toNat.testBit (t-64)=true ∧ w.toNat.testBit (t-64)=true)).1

theorem machine_clears_sound {last : Array Mask} {fuel b : ℕ} {need choices : Mask}
    (yes : clears last fuel need choices=true) (survives : choices.bit b=true) :
    ∃ t : Fin last.size, need.bit t.val=true ∧ last[t.val].bit b=false := by
  induction fuel generalizing need choices with
  | zero =>
    exact False.elim (Bool.noConfusion ((bit_of_empty (by simpa [clears] using yes) b).symm.trans survives))
  | succ n ih =>
    have notEmpty : choices.empty=false := by
      cases c : choices.empty
      · rfl
      · exact False.elim (Bool.noConfusion ((bit_of_empty c b).symm.trans survives))
    by_cases noTime : need.empty=true
    · simp [clears,notEmpty,noTime] at yes
    by_cases kb : need.pick < last.size
    · by_cases available : need.bit need.pick=true
      · have further : clears last n need.consume (choices.inter last[need.pick])=true := by
          simpa [clears,notEmpty,noTime,kb,available] using yes
        by_cases blk : last[need.pick].bit b=true
        · obtain ⟨t,good,free⟩ := ih further (by rw [bit_inter];simp [survives,blk])
          refine ⟨t,?_,free⟩
          unfold Mask.consume at good
          split at good
          · exact bit_shrink_low good
          · exact bit_shrink_high good
        · exact ⟨⟨_,kb⟩,available,Bool.eq_false_iff.mpr blk⟩
      · simp [clears,notEmpty,noTime,kb,available] at yes
    · simp [clears,notEmpty,noTime,kb] at yes

def timeTable (p w : ℕ) : Array Mask := ((table p w).map Mask.ofNat).toArray

def lastTable (p w : ℕ) : Array Mask :=
  ((List.range p).map (fun k => Mask.ofNat (badPhases p w k))).toArray

def passesMachine (p : ℕ) (v : Fin 5 → ℕ) : Bool :=
  passesTables (Mask.ofNat (rowMask p (v 0) 0)) (Mask.ofNat (allPhases p))
    (timeTable p (v 1)) (timeTable p (v 2)) (timeTable p (v 3)) (lastTable p (v 4))

theorem passes_of_machine {p : ℕ} (hp : p≤128) {v : Fin 5 → ℕ} (yes : passesMachine p v=true) :
    passes p v=true := by
  apply List.all_eq_true.mpr;intro a ha
  apply List.all_eq_true.mpr;intro b hb
  apply List.all_eq_true.mpr;intro c hc
  apply List.all_eq_true.mpr;intro d hd
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hd
  have jp := List.mem_range.mp hj
  have one {w x : ℕ} (h : x∈table p w) : Mask.ofNat x∈timeTable p w := by
    simp [timeTable]
    exact ⟨x,h,rfl⟩
  have a1 := Array.all_eq_true_iff_forall_mem.mp yes (Mask.ofNat a) (one ha)
  have a2 := Array.all_eq_true_iff_forall_mem.mp a1 (Mask.ofNat b) (one hb)
  have a3 := Array.all_eq_true_iff_forall_mem.mp a2 (Mask.ofNat c) (one hc)
  have live : (Mask.ofNat (allPhases p)).bit j=true := by
    rw [bit_ofNat (jp.trans_le hp)]
    change (BitVec.allOnes p).getLsbD j=true
    simp [jp]
  obtain ⟨t,prep,last⟩ := machine_clears_sound a3 live
  have tp : t.val<p := by simpa [lastTable] using t.isLt
  have th : t.val<128 := tp.trans_le hp
  have old : (((rowMask p (v 0) 0).testBit t.val=true ∧ a.testBit t.val=true) ∧ b.testBit t.val=true) ∧
      c.testBit t.val=true := by simpa [bit_inter,bit_ofNat th] using prep
  have hlast : (badPhases p (v 4) t.val).testBit j=false := by simpa [lastTable,bit_ofNat (jp.trans_le hp)] using last
  have htest : (rowMask p (v 4) j).testBit t.val=true := bit_rowMask.mpr
    ⟨tp,le_of_not_gt (fun bad => Bool.noConfusion (((bit_badPhases jp).mpr bad).symm.trans hlast))⟩
  apply bne_iff_ne.mpr
  intro zero
  have r := congrArg (fun n : ℕ => n.testBit t.val) zero
  simp [old.1.1.1,old.1.1.2,old.1.2,old.2,htest] at r

end Shifted.GridMachine
