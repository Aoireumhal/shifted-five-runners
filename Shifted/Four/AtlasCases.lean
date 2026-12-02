module
public import Shifted.Four.Atlas.P19
public import Shifted.Four.Atlas.P23
public import Shifted.Four.Atlas.P29
public import Shifted.Four.Atlas.P31
public import Shifted.Four.Atlas.P37
public import Shifted.Four.Atlas.P41
public import Shifted.Four.Atlas.P43
public import Shifted.Four.Atlas.P47
public import Shifted.Four.Atlas.P53
public import Shifted.Four.Atlas.P59
public import Shifted.Four.Atlas.P61
public import Shifted.Four.Atlas.P67
public import Shifted.Four.Atlas.P71
public import Shifted.Four.Atlas.P73
public import Shifted.Four.Atlas.P79
public import Shifted.Four.Atlas.P83
public import Shifted.Four.Atlas.P89
public import Shifted.Four.Atlas.P97
public import Shifted.Four.Atlas.P103
@[expose] public section
namespace Shifted.Four.Atlas
def allBlocks : List (ℕ × List ℕ) := [(19,P19.rows),(23,P23.rows),(29,P29.rows),(31,P31.rows),(37,P37.rows),(41,P41.rows),(43,P43.rows),(47,P47.rows),(53,P53.rows),(59,P59.rows),(61,P61.rows),(67,P67.rows),(71,P71.rows),(73,P73.rows),(79,P79.rows),(83,P83.rows),(89,P89.rows),(97,P97.rows),(103,P103.rows)]
def entries := (allBlocks.flatMap fun b => b.2.map fun x => (b.1,x)).toArray
theorem entries_good (i : ℕ) (p z : ℕ) (h : entries[i]?=some (p,z)) : 0<p ∧ GridOn (decode z) p (fun _ => True) := by
  have member := Array.mem_of_getElem? h
  change _∈List.toArray _ at member
  obtain ⟨b,hb,hh⟩ := List.mem_flatMap.mp (List.mem_toArray.mp member)
  obtain ⟨x,hx,j⟩ := List.mem_map.mp hh
  simp only [Prod.mk.injEq] at j
  obtain ⟨rfl,rfl⟩ := j
  simp only [allBlocks,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide,grid_of_block (by decide) P19.checked hx⟩
  · exact ⟨by decide,grid_of_block (by decide) P23.checked hx⟩
  · exact ⟨by decide,grid_of_block (by decide) P29.checked hx⟩
  · exact ⟨by decide,grid_of_block (by decide) P31.checked hx⟩
  · exact ⟨by decide,grid_of_block (by decide) P37.checked hx⟩
  · exact ⟨by decide,grid_of_block (by decide) P41.checked hx⟩
  · exact ⟨by decide,grid_of_block (by decide) P43.checked hx⟩
  · exact ⟨by decide,grid_of_block (by decide) P47.checked hx⟩
  · exact ⟨by decide,grid_of_block (by decide) P53.checked hx⟩
  · exact ⟨by decide,grid_of_block (by decide) P59.checked hx⟩
  · exact ⟨by decide,grid_of_block (by decide) P61.checked hx⟩
  · exact ⟨by decide,grid_of_block (by decide) P67.checked hx⟩
  · exact ⟨by decide,grid_of_block (by decide) P71.checked hx⟩
  · exact ⟨by decide,grid_of_block (by decide) P73.checked hx⟩
  · exact ⟨by decide,grid_of_block (by decide) P79.checked hx⟩
  · exact ⟨by decide,grid_of_block (by decide) P83.checked hx⟩
  · exact ⟨by decide,grid_of_block (by decide) P89.checked hx⟩
  · exact ⟨by decide,grid_of_block (by decide) P97.checked hx⟩
  · exact ⟨by decide,grid_of_block (by decide) P103.checked hx⟩
end Shifted.Four.Atlas
