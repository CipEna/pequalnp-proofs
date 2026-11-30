import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T910K6P2Q1
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨6,12,14,12⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,78⟩,0,0,0,0,0⟩,⟨⟨37,15,18,3,13,0,6,162,48,54,78⟩,0,0,0,0,0⟩,78⟩
theorem valid0 : Checked c0 6 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c1 : Cert := ⟨⟨10,3,3,7⟩,⟨⟨0,0,0,0,0,0,0,2592,0,2160,8574⟩,624,432,0,112,0⟩,⟨⟨2116,900,1080,180,698,0,371,15910,2836,6414,8574⟩,1238,619,619,0,0⟩,8574⟩
theorem valid1 : Checked c1 6 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c2 : Cert := ⟨⟨10,3,7,3⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,16506⟩,0,0,0,0,0⟩,⟨⟨4090,1764,3051,441,1418,0,1310,29898,5344,11214,16506⟩,2043,711,711,162,0⟩,16506⟩
theorem valid2 : Checked c2 6 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c3 : Cert := ⟨⟨10,7,3,3⟩,⟨⟨0,0,1524,381,0,0,2286,23205,0,15204,42636⟩,3675,1905,2401,340,0⟩,⟨⟨15864,6610,18840,1322,5288,0,2644,115020,21152,27432,42636⟩,1818,0,0,0,1818⟩,42636⟩
theorem valid3 : Checked c3 6 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c4 : Cert := ⟨⟨14,3,3,3⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,80⟩,0,0,0,0,0⟩,⟨⟨0,11,42,2,0,0,12,234,0,48,80⟩,10,0,0,0,10⟩,80⟩
theorem valid4 : Checked c4 6 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0,c1,c2,c3,c4]
theorem checked : Table leftOver 6 9 10 2 1 1 4 4 14 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
end Cached8101.Cross.BlockBudget.T910K6P2Q1
#print axioms Cached8101.Cross.BlockBudget.T910K6P2Q1.checked
