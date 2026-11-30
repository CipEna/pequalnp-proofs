import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T910K8P2Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨10,4,6,4⟩,⟨⟨377,91,208,39,143,39,78,1248,468,546,858⟩,0,0,0,0,0⟩,⟨⟨224,28,104,20,88,32,52,648,272,312,858⟩,0,0,0,0,0⟩,858⟩
theorem valid0 : Checked c0 8 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c1 : Cert := ⟨⟨7,4,8,4⟩,⟨⟨1500,250,468,125,750,109,250,3750,1500,1750,2750⟩,0,0,0,0,0⟩,⟨⟨916,100,166,52,500,31,83,1944,916,1000,2750⟩,32,16,0,8,0⟩,2750⟩
theorem valid1 : Checked c1 8 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c2 : Cert := ⟨⟨12,1,1,3⟩,⟨⟨24745,0,8484,2121,12019,707,4242,227856,25452,143319,168771⟩,63933,26361,0,14241,0⟩,⟨⟨10164,0,2142,504,4788,0,1008,33264,10752,25452,168771⟩,6972,504,9450,252,0⟩,168771⟩
theorem valid2 : Checked c2 8 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c3 : Cert := ⟨⟨12,1,3,1⟩,⟨⟨430,86,215,43,172,0,86,1419,516,688,1032⟩,43,0,129,0,43⟩,⟨⟨128,0,64,16,56,16,64,672,144,344,1032⟩,96,48,32,24,0⟩,1032⟩
theorem valid3 : Checked c3 8 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c4 : Cert := ⟨⟨12,3,1,1⟩,⟨⟨300,0,150,50,150,0,200,3280,300,1890,2410⟩,860,360,250,230,0⟩,⟨⟨278,0,150,13,104,0,26,702,348,520,2410⟩,73,0,97,0,0⟩,2410⟩
theorem valid4 : Checked c4 8 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c5 : Cert := ⟨⟨14,1,1,1⟩,⟨⟨42,0,84,21,14,0,119,1176,56,609,861⟩,252,126,63,63,0⟩,⟨⟨102,0,57,3,42,12,6,306,120,252,861⟩,63,0,72,0,0⟩,861⟩
theorem valid5 : Checked c5 8 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0,c1,c2,c3,c4,c5]
theorem checked : Table leftOver 8 9 10 2 3 1 4 4 14 := by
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
end Cached8101.Cross.BlockBudget.T910K8P2Q3
#print axioms Cached8101.Cross.BlockBudget.T910K8P2Q3.checked
