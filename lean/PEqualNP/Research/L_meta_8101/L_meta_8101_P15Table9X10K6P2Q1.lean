import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Next910K6P2Q1
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨7,12,15,12⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,78⟩,0,0,0,0,0⟩,⟨⟨37,15,18,3,13,0,6,162,48,54,78⟩,0,0,0,0,0⟩,78⟩
theorem valid0 : Checked c0 6 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c1 : Cert := ⟨⟨11,3,7,3⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,48⟩,0,0,0,0,0⟩,⟨⟨12,4,9,1,4,0,2,90,16,36,48⟩,7,3,3,0,0⟩,48⟩
theorem valid1 : Checked c1 6 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c2 : Cert := ⟨⟨15,3,3,3⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,80⟩,0,0,0,0,0⟩,⟨⟨0,11,42,2,0,0,12,234,0,48,80⟩,10,0,0,0,10⟩,80⟩
theorem valid2 : Checked c2 6 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c3 : Cert := ⟨⟨9,1,3,7⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,8⟩,0,0,0,0,0⟩,⟨⟨0,3,0,0,0,0,0,18,0,8,8⟩,4,0,0,1,0⟩,8⟩
theorem valid3 : Checked c3 6 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c4 : Cert := ⟨⟨9,5,1,3⟩,⟨⟨0,0,0,0,0,0,0,1392,0,1140,2850⟩,464,126,212,63,0⟩,⟨⟨720,300,1586,60,240,0,120,8268,960,1710,2850⟩,270,0,31,0,177⟩,2850⟩
theorem valid4 : Checked c4 6 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c5 : Cert := ⟨⟨11,1,1,5⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,27⟩,0,0,0,0,0⟩,⟨⟨0,6,0,0,0,0,0,54,0,27,27⟩,13,3,0,3,0⟩,27⟩
theorem valid5 : Checked c5 6 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c6 : Cert := ⟨⟨9,5,3,1⟩,⟨⟨0,0,0,0,0,0,0,969,0,912,4200⟩,228,57,209,0,0⟩,⟨⟨576,240,1288,48,192,0,96,6592,768,3288,4200⟩,600,0,0,0,200⟩,4200⟩
theorem valid6 : Checked c6 6 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c7 : Cert := ⟨⟨9,7,1,1⟩,⟨⟨0,0,108,36,0,0,216,1314,0,558,1302⟩,270,108,90,90,0⟩,⟨⟨372,155,372,31,124,0,62,2418,496,744,1302⟩,93,0,0,0,0⟩,1302⟩
theorem valid7 : Checked c7 6 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c8 : Cert := ⟨⟨11,5,1,1⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,15⟩,0,0,0,0,0⟩,⟨⟨0,0,5,0,0,0,0,20,0,15,15⟩,3,0,0,0,0⟩,15⟩
theorem valid8 : Checked c8 6 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c9 : Cert := ⟨⟨8,3,1,5⟩,⟨⟨0,0,0,0,0,0,0,108,0,72,240⟩,36,18,0,9,0⟩,⟨⟨76,30,36,6,28,0,12,450,96,168,240⟩,30,12,0,0,0⟩,240⟩
theorem valid9 : Checked c9 6 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c10 : Cert := ⟨⟨9,2,0,4⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,7⟩,0,0,0,0,0⟩,⟨⟨0,3,0,0,0,0,0,18,0,7,7⟩,3,0,0,1,0⟩,7⟩
theorem valid10 : Checked c10 6 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10]
theorem checked : Table leftOver 6 9 10 2 1 1 4 4 15 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5
  · exact valid6
  · exact valid7
  · exact valid8
  · exact valid9
  · exact valid10
end Cached8101.Cross.BlockBudget.Next910K6P2Q1
#print axioms Cached8101.Cross.BlockBudget.Next910K6P2Q1.checked
