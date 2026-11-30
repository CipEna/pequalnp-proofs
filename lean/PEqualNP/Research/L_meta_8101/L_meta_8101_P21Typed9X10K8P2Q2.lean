import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K8P2Q2
namespace Cached8101.Cross.BlockBudget.P21Typed9X10K8P2Q2
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨14,2,3,3⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨50,4,45,6,14,5,18,210,72,84,156⟩,0,2,0,0,0⟩,0⟩
theorem valid0:TypeValid c0 8 9 10 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨14,2,3,3⟩,⟨⟨2408,564,1338,258,860,0,516,16152,3096,9021,12393⟩,2061,1197,0,337,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid1:TypeValid c1 8 9 10 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c2:Cert:=⟨⟨12,2,2,3⟩,⟨⟨3196,819,3075,411,1018,0,1014,16539,4356,6912,11844⟩,867,603,0,201,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid2:TypeValid c2 8 9 10 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c3:Cert:=⟨⟨13,1,1,3⟩,⟨⟨197,39,168,21,71,0,42,1344,252,696,948⟩,228,108,0,54,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid3:TypeValid c3 8 9 10 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c4:Cert:=⟨⟨14,2,2,2⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨120,9,120,24,36,6,112,720,168,216,600⟩,0,15,0,0,0⟩,0⟩
theorem valid4:TypeValid c4 8 9 10 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c5:Cert:=⟨⟨12,2,3,1⟩,⟨⟨368,118,247,43,125,0,96,1707,486,722,1224⟩,75,0,72,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid5:TypeValid c5 8 9 10 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c6:Cert:=⟨⟨14,1,1,1⟩,⟨⟨68,30,108,18,17,17,75,648,102,240,456⟩,44,24,0,12,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid6:TypeValid c6 8 9 10 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c7:Cert:=⟨⟨13,2,2,0⟩,⟨⟨14,3,42,3,5,0,12,102,18,48,87⟩,9,0,0,0,9⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid7:TypeValid c7 8 9 10 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c8:Cert:=⟨⟨13,0,0,3⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨16,6,18,2,4,0,6,96,24,42,66⟩,10,0,0,3,0⟩,0⟩
theorem valid8:TypeValid c8 8 9 10 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c9:Cert:=⟨⟨14,0,0,2⟩,⟨⟨0,6,0,0,0,0,0,48,0,30,30⟩,20,0,0,5,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid9:TypeValid c9 8 9 10 4 5:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨0,0,2⟩,⟨12,1,0,3⟩),(⟨0,0,2⟩,⟨12,2,0,2⟩),(⟨0,0,2⟩,⟨13,1,0,2⟩),(⟨0,1,1⟩,⟨12,0,2,2⟩),(⟨0,1,1⟩,⟨13,0,2,1⟩)]
def cs:List Cert:=[c0,c1,c2,c3,c4,c5,c6,c7,c8,c9]
theorem checked:TypesTable rest T21A910K8P2Q2.leftOver 8 9 10 2 2 2 4 5:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
end Cached8101.Cross.BlockBudget.P21Typed9X10K8P2Q2
#print axioms Cached8101.Cross.BlockBudget.P21Typed9X10K8P2Q2.checked
