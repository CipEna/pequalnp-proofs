import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T910K7P2Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨6,8,12,8⟩,⟨⟨84,0,36,7,42,7,14,222,84,609,609⟩,16,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,609⟩,0,0,0,0,0⟩,609⟩
theorem valid0 : Checked c0 7 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c1 : Cert := ⟨⟨10,7,3,3⟩,⟨⟨443,0,168,42,191,0,84,2847,504,6138,6138⟩,477,279,279,60,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,6138⟩,0,0,0,0,0⟩,6138⟩
theorem valid1 : Checked c1 7 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c2 : Cert := ⟨⟨10,3,3,7⟩,⟨⟨263,0,96,24,119,0,48,1239,288,2910,2910⟩,183,129,0,34,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,2910⟩,0,0,0,0,0⟩,2910⟩
theorem valid2 : Checked c2 7 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c3 : Cert := ⟨⟨10,3,7,3⟩,⟨⟨20,0,10,2,8,3,4,60,24,158,158⟩,4,0,6,0,3⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,158⟩,0,0,0,0,0⟩,158⟩
theorem valid3 : Checked c3 7 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c4 : Cert := ⟨⟨14,3,3,3⟩,⟨⟨360,0,285,60,90,45,180,6132,540,11286,11286⟩,1158,618,618,136,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,11286⟩,0,0,0,0,0⟩,11286⟩
theorem valid4 : Checked c4 7 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c5 : Cert := ⟨⟨9,1,3,3⟩,⟨⟨632,0,228,57,290,0,114,2478,684,6159,6159⟩,324,240,0,66,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,6159⟩,0,0,0,0,0⟩,6159⟩
theorem valid5 : Checked c5 7 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0,c1,c2,c3,c4,c5]
theorem checked : Table leftOver 7 9 10 2 3 0 4 4 14 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5
end Cached8101.Cross.BlockBudget.T910K7P2Q3
#print axioms Cached8101.Cross.BlockBudget.T910K7P2Q3.checked
