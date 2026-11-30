import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Eleven9X11K7P2Q2
namespace Cached8101.Cross.BlockBudget.P16Typed9X11K7P2Q2
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨12,3,3,3⟩,⟨⟨0,0,0,0,0,0,0,191,0,168,168⟩,45,23,15,4,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:TypeValid c0 7 9 11 3 3:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨12,3,3,3⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨5430,0,3237,546,1623,0,1284,38064,7614,21996,28914⟩,4602,2184,2184,325,0⟩,0⟩
theorem valid1:TypeValid c1 7 9 11 3 3:=⟨by decide +kernel,by decide +kernel⟩
def c2:Cert:=⟨⟨10,2,2,2⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨556,0,342,48,196,3,96,2184,720,1176,1980⟩,180,0,60,0,30⟩,0⟩
theorem valid2:TypeValid c2 7 9 11 3 3:=⟨by decide +kernel,by decide +kernel⟩
def c3:Cert:=⟨⟨11,1,1,2⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨134,0,93,12,44,0,24,516,180,264,408⟩,30,0,0,0,0⟩,0⟩
theorem valid3:TypeValid c3 7 9 11 3 3:=⟨by decide +kernel,by decide +kernel⟩
def c4:Cert:=⟨⟨9,2,1,3⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨221,0,97,18,86,0,36,624,270,336,585⟩,15,0,5,0,0⟩,0⟩
theorem valid4:TypeValid c4 7 9 11 3 3:=⟨by decide +kernel,by decide +kernel⟩
def c5:Cert:=⟨⟨10,1,1,3⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨198,0,120,18,63,0,36,840,270,416,606⟩,64,36,0,18,0⟩,0⟩
theorem valid5:TypeValid c5 7 9 11 3 3:=⟨by decide +kernel,by decide +kernel⟩
def c6:Cert:=⟨⟨8,3,3,1⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨212,22,78,18,77,0,36,912,270,462,774⟩,78,2,72,0,0⟩,0⟩
theorem valid6:TypeValid c6 7 9 11 3 3:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨0,0,1⟩,⟨12,0,0,3⟩),(⟨0,0,1⟩,⟨12,1,0,2⟩)]
def cs:List Cert:=[c0,c1,c2,c3,c4,c5,c6]
theorem checked:TypesTable rest Eleven911K7P2Q2.leftOver 7 9 11 2 2 1 3 3:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5
  · exact valid6
end Cached8101.Cross.BlockBudget.P16Typed9X11K7P2Q2
#print axioms Cached8101.Cross.BlockBudget.P16Typed9X11K7P2Q2.checked
