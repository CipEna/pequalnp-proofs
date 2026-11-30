import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Numeric0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Numeric1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Numeric2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Numeric3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Numeric4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Numeric5
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Numeric6
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Numeric7
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Numeric8
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Numeric9
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Numeric10
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Numeric11
namespace Cached8101.Cross.BlockBudget.Cert17
def denied (k:Nat):List Caps:=if k=6 then [⟨5,4,4,2⟩,⟨5,4,5,1⟩,⟨6,4,4,1⟩,⟨6,5,4,0⟩,⟨7,4,3,1⟩,⟨8,3,3,1⟩] else if k=7 then [⟨9,2,2,2⟩,⟨9,3,2,1⟩,⟨9,3,3,0⟩,⟨10,2,3,0⟩,⟨11,1,2,1⟩,⟨11,2,2,0⟩] else []
def squareCrossShapes (k:Nat):List Caps:=if k=6 then [⟨6,3,3,3⟩,⟨6,3,4,2⟩,⟨6,4,3,2⟩,⟨7,3,3,2⟩,⟨12,0,0,3⟩] else if k=7 then [⟨10,2,2,1⟩,⟨11,1,1,2⟩,⟨12,1,1,1⟩] else []
theorem deniedProfile {D k} (signs:k=6 ∨ k=7) (m:D∈denied k):¬Five17.SmallProfile SquareBank17.bound 9 k (9-k) 2 (k-6) D:=by
  rcases signs with rfl|rfl
  · change D∈[⟨5,4,4,2⟩,⟨5,4,5,1⟩,⟨6,4,4,1⟩,⟨6,5,4,0⟩,⟨7,4,3,1⟩,⟨8,3,3,1⟩] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact SqCert17.N0.none
    · exact SqCert17.N1.none
    · exact SqCert17.N2.none
    · exact SqCert17.N3.none
    · exact SqCert17.N4.none
    · exact SqCert17.N5.none
  · change D∈[⟨9,2,2,2⟩,⟨9,3,2,1⟩,⟨9,3,3,0⟩,⟨10,2,3,0⟩,⟨11,1,2,1⟩,⟨11,2,2,0⟩] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact SqCert17.N6.none
    · exact SqCert17.N7.none
    · exact SqCert17.N8.none
    · exact SqCert17.N9.none
    · exact SqCert17.N10.none
    · exact SqCert17.N11.none
end Cached8101.Cross.BlockBudget.Cert17
#print axioms Cached8101.Cross.BlockBudget.Cert17.deniedProfile
