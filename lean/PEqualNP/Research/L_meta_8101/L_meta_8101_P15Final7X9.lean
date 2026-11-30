import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Family7X9
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Marker9X9K7P2Q2
namespace Cached8101.Cross.BlockBudget.P15Final7X9
set_option maxHeartbeats 1200000
def rows:Nat→Nat→List (TypeCount×Caps)
 | 2,2 => P15Marker9X9K7P2Q2.rest
 | _,_ => []
theorem checked {K f S c p q m D} (C:State K f S c 7 9 9 p q m D) (h:(countTypes K f c,D)∈P15Family7X9.rows p q):
   (countTypes K f c,D)∈rows p q:=by
  by_cases b0:p=2 ∧ q=2
  · obtain ⟨rfl,rfl⟩:=b0
    exact C.markerRows P15Marker9X9K7P2Q2.checked h
  have nil:P15Family7X9.rows p q=[]:=by unfold P15Family7X9.rows;split <;> first | rfl | omega
  rw [nil] at h;exact (List.not_mem_nil h).elim
end Cached8101.Cross.BlockBudget.P15Final7X9
#print axioms Cached8101.Cross.BlockBudget.P15Final7X9.checked
