module
public import Shifted.LVP.LeafChart

@[expose] public section

namespace Shifted.LVP

inductive Edge where
  | sign
  | cut (pivot : I) (why : Exclusion)
  | use (pivot : I) (index s t : ℕ)
  deriving Repr

inductive Rule where
  | cut (why : Exclusion)
  | leaf (chart : LeafChart) (index : ℕ)
  | branch (index : ℕ) (edges : List Edge)
  deriving Repr

abbrev Catalog := ℕ → Option System

def edgeCheck (C : Conditions) (prev : Array Rows) (A : Rows) (r : Lin) : Edge → Bool
  | .sign => nonzeroSign (combination r A)
  | .cut j why => let w := combination r A
                  entry w j != 0 && excludes C (eliminated A w j) why
  | .use j i s t => let w := combination r A
                    entry w j != 0 && prev[i]?.any (fun B => proportional (eliminated A w j) B s t)

def ruleCheck (C : Conditions) (cat : Catalog) (prev : Array Rows) (A : Rows) : Rule → Bool
  | .cut why => excludes C A why
  | .leaf chart i => (cat i).any (fun sys => chartMatches C A chart sys)
  | .branch i edges => C.partners[i]?.any (fun P => aligned (fun e r => edgeCheck C prev A r e) edges P)

def Known (C : Conditions) (prev : Array Rows) := ∀ (i : ℕ) B,prev[i]?=some B → Impossible C B

def CatalogGood (cat : Catalog) := ∀ i s,cat i=some s → ∀ x,¬ Satisfies s x

private theorem edge_sound {C : Conditions} {prev : Array Rows} {A : Rows} {r : Lin} {e : Edge}
    (hk : Known C prev) (he : edgeCheck C prev A r e=true)
    {x : Coords} (hx : ∀ i,0<x i) (hz : dot r (matVal A x)=0) (hm : Model C (matVal A x)) : False := by
  rw [← combination_dot] at hz
  cases e with
  | sign => exact sign_dot he hx hz
  | cut j why =>
    simp only [edgeCheck,Bool.and_eq_true,bne_iff_ne] at he
    exact exclusion_sound why he.2 x hx (eliminated_model he.1 hz hm)
  | use j i s t =>
    simp only [edgeCheck,Bool.and_eq_true,bne_iff_ne] at he
    obtain ⟨B,hB,hp⟩ := (Option.any_eq_true _ _).mp he.2
    exact proportional_sound hp (hk i B hB) x hx (eliminated_model he.1 hz hm)

theorem rule_sound {C : Conditions} {cat : Catalog} {prev : Array Rows} {A : Rows} {rule : Rule}
    (hc : CatalogGood cat) (hk : Known C prev) (ok : ruleCheck C cat prev A rule=true) : Impossible C A := by
  cases rule with
  | cut why => exact exclusion_sound why ok
  | leaf c i =>
    obtain ⟨s,hs,hm⟩ := (Option.any_eq_true _ _).mp ok
    exact chart_impossible hm (hc i s hs)
  | branch i es =>
    obtain ⟨P,hP,covered⟩ := (Option.any_eq_true _ _).mp ok
    intro x hx hm
    obtain ⟨r,hr,hz⟩ := hm.2.2 P (List.mem_of_getElem? hP)
    obtain ⟨e,_,he⟩ := aligned_exists covered hr
    exact edge_sound hk he hx hz hm

abbrev Node := Rows × Rule

def checkNodes (C : Conditions) (cat : Catalog) (prev : Array Rows) : List Node → Bool
  | [] => true
  | (A,rule)::rest => ruleCheck C cat prev A rule && checkNodes C cat (prev.push A) rest

theorem known_push {C : Conditions} {v : Array Rows} {A : Rows} (h : Known C v)
    (ha : Impossible C A) : Known C (v.push A) := by
  intro i B e
  rw [Array.getElem?_push] at e
  split at e
  · cases e; exact ha
  · exact h i B e

theorem checked_each {C : Conditions} {cat : Catalog} (hc : CatalogGood cat) {prev : Array Rows}
    (hk : Known C prev) {nodes : List Node} (h : checkNodes C cat prev nodes=true) :
    ∀ n∈nodes,Impossible C n.1 := by
  induction nodes generalizing prev with
  | nil => simp
  | cons n ns ih =>
    obtain ⟨A,rule⟩ := n
    simp only [checkNodes,Bool.and_eq_true] at h
    have ha := rule_sound hc hk h.1
    intro n hn
    rcases List.mem_cons.mp hn with rfl|ht
    · exact ha
    · exact ih (known_push hk ha) h.2 n ht

end Shifted.LVP
