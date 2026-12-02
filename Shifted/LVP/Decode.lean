module
public import Shifted.LVP.Trace
public import Shifted.LVP.Terminals

@[expose] public section
namespace Shifted.LVP

def catalog (i : ℕ) : Option System := do
  let block ← Terminals.blocks[i/25]?
  let pair ← block[i%25]?
  return pair.1

theorem catalog_good : CatalogGood catalog := by
  intro i s e
  unfold catalog at e
  cases h : Terminals.blocks[i/25]? with
  | none => simp [h] at e
  | some block =>
    cases j : block[i%25]? with
    | none => simp [h,j] at e
    | some pair =>
      simp [h,j] at e
      subst s
      exact Terminals.all_excluded block (List.mem_of_getElem? h) pair (List.mem_of_getElem? j)

/-- Sparse row-major entries encode signed coefficients with zigzag naturals. -/
def matrix (entries : List ℕ) : Rows :=
  let data := entries.foldl (fun (a : Array ℤ) t =>
    let z := t / 100
    let c : ℤ := if z%2=0 then ((z/2:ℕ):ℤ) else -(((z+1)/2:ℕ):ℤ)
    a.setIfInBounds (t%100) c) (Array.replicate 100 0)
  List.ofFn fun i : I => List.ofFn fun j : I => data[10*i.val+j.val]?.getD 0

def why (k : ℕ) : Exclusion :=
  if k<10 then .linear k else if k<20 then .quadratic ((k-10)/2) (k%2==1) else .partners (k-20)

def ix (k : ℕ) : I := Fin.ofNat 10 k

def unpackEdges : List ℕ → List Edge
  | [] => []
  | 0::ts => .sign :: unpackEdges ts
  | (j+1)::ts => if j<10 then (match ts with
      | k::ks => .cut (ix j) (why k) :: unpackEdges ks
      | [] => []) else (match ts with
      | i::s::t::ks => .use (ix (j-10)) i s t :: unpackEdges ks
      | _ => [])

def unpackRule : List ℕ → Rule
  | 0::i::_ => .cut (why i)
  | 1::a::b::c::d::i::_ => .leaf ⟨ix a,ix b,ix c,ix d⟩ i
  | 2::i::ts => .branch i (unpackEdges ts)
  | _ => .branch 100 []

def line (s : String) : Node :=
  let ns := (s.splitOn " ").map (fun t => t.toNat?.getD 0)
  let n := ns.head?.getD 0
  (matrix (ns.tail.take n),unpackRule (ns.tail.drop n))

def decodeNodes (s : String) : List Node := ((s.splitOn "\n").filter (· != "")).map line

theorem known_empty (C : Conditions) : Known C #[] := by simp [Known]

def appendNodes (a : Array Rows) (ns : List Node) : Array Rows :=
  ns.foldl (fun v n => v.push n.1) a

theorem known_append {C : Conditions} {cat : Catalog} (hc : CatalogGood cat) {prev : Array Rows}
    (hk : Known C prev) {ns : List Node} (h : checkNodes C cat prev ns=true) : Known C (appendNodes prev ns) := by
  induction ns generalizing prev with
  | nil => exact hk
  | cons n ns ih =>
    obtain ⟨A,r⟩ := n
    simp only [checkNodes,Bool.and_eq_true] at h
    exact ih (known_push hk (rule_sound hc hk h.1)) h.2
end Shifted.LVP
