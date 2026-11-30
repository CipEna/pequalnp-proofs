import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Square17T99K7P1Q2
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨7,10,10,10⟩,⟨⟨11571,7182,8379,1197,4389,0,2394,67032,14364,16758,26334⟩,0,0,0,0,0⟩,⟨⟨5684,441,3024,570,2264,570,1140,20136,6840,9576,26334⟩,798,1197,0,150,0⟩,26334⟩
theorem valid0 : Checked c0 7 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c1 : Cert := ⟨⟨11,3,7,7⟩,⟨⟨472846,321300,374850,53550,185269,0,129582,3005520,575154,683214,1111614⟩,480,960,0,0,0⟩,⟨⟨177024,0,110016,18000,69024,17040,36000,784224,216000,428400,1111614⟩,85824,76032,0,23712,0⟩,1111614⟩
theorem valid1 : Checked c1 7 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c2 : Cert := ⟨⟨11,7,3,3⟩,⟨⟨532,474,588,84,196,0,280,4704,672,840,1680⟩,0,30,0,0,0⟩,⟨⟨490,0,280,50,190,125,100,1440,600,840,1680⟩,70,0,140,0,35⟩,1680⟩
theorem valid2 : Checked c2 7 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c3 : Cert := ⟨⟨13,1,3,3⟩,⟨⟨69,90,105,15,21,0,58,840,96,126,306⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,252,0,180,306⟩,84,36,0,18,0⟩,306⟩
theorem valid3 : Checked c3 7 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c4 : Cert := ⟨⟨13,3,1,1⟩,⟨⟨0,165,453,42,0,0,294,3405,0,1380,1884⟩,558,192,0,105,0⟩,⟨⟨96,0,88,16,24,24,48,768,144,504,1884⟩,104,8,184,0,0⟩,1884⟩
theorem valid4 : Checked c4 7 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c5 : Cert := ⟨⟨15,1,1,1⟩,⟨⟨0,0,42,6,0,0,42,336,0,90,180⟩,32,36,0,6,0⟩,⟨⟨0,0,0,0,0,0,0,90,0,90,180⟩,30,0,45,0,0⟩,180⟩
theorem valid5 : Checked c5 7 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0,c1,c2,c3,c4,c5]
theorem checked : Table leftOver 7 9 9 1 2 2 5 5 15 := by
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
end Cached8101.Cross.BlockBudget.Square17T99K7P1Q2
#print axioms Cached8101.Cross.BlockBudget.Square17T99K7P1Q2.checked
