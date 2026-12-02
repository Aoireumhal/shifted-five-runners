module
public import Shifted.TightTen

@[expose] public section
namespace Shifted.LastTen
set_option maxRecDepth 10000

def c0 : NearCertificate := ⟨fiveTuple 2 79 81 83 111,4,111,fiveTuple 0 3 3 3 4,3,(-77),0⟩
theorem good0 : Good c0.v := by
  apply good_of_quarter_certificate c0 (by decide) (by decide) (by decide) (by decide) ?_ (by decide)
  apply signed_quarter_of_integer_template _ 0 1 2 3 6 2 8 <;> decide

def c1 : NearCertificate := ⟨fiveTuple 3 36 39 75 172,9,172,fiveTuple 0 2 2 4 9,2,(-33),0⟩
theorem good1 : Good c1.v := by
  apply good_of_quarter_certificate c1 (by decide) (by decide) (by decide) (by decide) ?_ (by decide)
  apply signed_quarter_of_integer_template _ 0 1 2 3 6 3 23 <;> decide

def c2 : NearCertificate := ⟨fiveTuple 7 29 178 185 192,1,192,fiveTuple 0 0 1 1 1,1,(-171),0⟩
theorem good2 : Good c2.v := by
  apply good_of_quarter_certificate c2 (by decide) (by decide) (by decide) (by decide) ?_ (by decide)
  apply signed_quarter_of_integer_template _ 1 2 3 0 7 2 8 <;> decide

def c3 : NearCertificate := ⟨fiveTuple 9 21 77 86 95,31,95,fiveTuple 3 7 25 28 31,22,(-68),0⟩
theorem good3 : Good c3.v := by
  apply good_of_quarter_certificate c3 (by decide) (by decide) (by decide) (by decide) ?_ (by decide)
  apply signed_quarter_of_integer_template _ 1 2 3 0 6 1 2 <;> decide

def c4 : NearCertificate := ⟨fiveTuple 9 22 86 108 194,18,194,fiveTuple 1 2 8 10 18,6,(-64),1⟩
theorem good4 : Good c4.v := by
  apply good_of_quarter_certificate c4 (by decide) (by decide) (by decide) (by decide) ?_ (by decide)
  apply signed_quarter_of_integer_template _ 1 2 3 0 4 1 2 <;> decide

def c5 : NearCertificate := ⟨fiveTuple 28 32 67 95 162,5,162,fiveTuple 1 1 2 3 5,1,(-39),0⟩
theorem good5 : Good c5.v := by
  apply good_of_quarter_certificate c5 (by decide) (by decide) (by decide) (by decide) ?_ (by decide)
  apply signed_quarter_of_integer_template _ 1 2 3 0 11 2 1 <;> decide

def c6 : NearCertificate := ⟨fiveTuple 31 61 73 134 207,14,207,fiveTuple 2 4 5 9 14,1,(-12),1⟩
theorem good6 : Good c6.v := by
  apply good_of_quarter_certificate c6 (by decide) (by decide) (by decide) (by decide) ?_ (by decide)
  apply signed_quarter_of_integer_template _ 1 2 3 0 13 8 4 <;> decide

def c7 : NearCertificate := ⟨fiveTuple 36 62 98 99 134,4,134,fiveTuple 1 2 3 3 4,1,(-26),0⟩
theorem good7 : Good c7.v := by
  apply good_of_quarter_certificate c7 (by decide) (by decide) (by decide) (by decide) ?_ (by decide)
  apply signed_quarter_of_integer_template _ 0 1 3 2 10 3 6 <;> decide

def c8 : NearCertificate := ⟨fiveTuple 50 53 86 103 156,9,156,fiveTuple 3 3 5 6 9,0,(-3),0⟩
theorem good8 : Good c8.v := by
  apply good_of_quarter_certificate c8 (by decide) (by decide) (by decide) (by decide) ?_ (by decide)
  apply signed_quarter_of_integer_template _ 0 2 3 1 9 2 3 <;> decide

def c9 : NearCertificate := ⟨fiveTuple 57 86 98 155 212,15,212,fiveTuple 4 6 7 11 15,3,(-41),0⟩
theorem good9 : Good c9.v := by
  apply good_of_quarter_certificate c9 (by decide) (by decide) (by decide) (by decide) ?_ (by decide)
  apply signed_quarter_of_integer_template _ 1 2 3 0 7 2 3 <;> decide

def rows : List NearCertificate := [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9]
theorem all_good {c : NearCertificate} (mem : c ∈ rows) : Good c.v := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good0
  · exact good1
  · exact good2
  · exact good3
  · exact good4
  · exact good5
  · exact good6
  · exact good7
  · exact good8
  · exact good9
end Shifted.LastTen
