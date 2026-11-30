import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Family6X10
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Marker9X10K6P1Q1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Marker9X10K6P1Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Marker9X10K6P2Q2
namespace Cached8101.Cross.BlockBudget.P15Final6X10
set_option maxHeartbeats 1200000
def rows:Nat→Nat→List (TypeCount×Caps)
 | 1,1 => P15Marker9X10K6P1Q1.rest
 | 1,2 => P15Marker9X10K6P1Q2.rest
 | 2,2 => P15Marker9X10K6P2Q2.rest
 | _,_ => []
theorem checked {K f S c p q m D} (C:State K f S c 6 9 10 p q m D) (h:(countTypes K f c,D)∈P15Family6X10.rows p q):
   (countTypes K f c,D)∈rows p q:=by
  by_cases b0:p=1 ∧ q=1
  · obtain ⟨rfl,rfl⟩:=b0
    exact C.markerRows P15Marker9X10K6P1Q1.checked h
  by_cases b1:p=1 ∧ q=2
  · obtain ⟨rfl,rfl⟩:=b1
    exact C.markerRows P15Marker9X10K6P1Q2.checked h
  by_cases b2:p=2 ∧ q=2
  · obtain ⟨rfl,rfl⟩:=b2
    exact C.markerRows P15Marker9X10K6P2Q2.checked h
  have nil:P15Family6X10.rows p q=[]:=by unfold P15Family6X10.rows;split <;> first | rfl | omega
  rw [nil] at h;exact (List.not_mem_nil h).elim
end Cached8101.Cross.BlockBudget.P15Final6X10
#print axioms Cached8101.Cross.BlockBudget.P15Final6X10.checked
