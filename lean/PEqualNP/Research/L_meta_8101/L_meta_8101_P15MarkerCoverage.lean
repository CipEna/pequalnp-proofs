import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerSound
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15StateCuts
namespace Cached8101.Cross.BlockBudget
set_option maxHeartbeats 900000
def MarkerTable (rest base:List (TypeCount×Caps)) (k a b p q d r:Nat):Prop:=
  ∃ls:List Cert,(∀C∈ls,MarkerValid C k a b p q d r) ∧
    ∀v∈base,v∈rest ∨ (ls.any fun C=>decide (MarkerCut C v.1 k a b p q v.2))=true

namespace State
variable {K f S c k a b p q m D} (C:State K f S c k a b p q m D)
include C
theorem markerRows {rest base} (tab:MarkerTable rest base k a b p q 4 4)
    (inBase:(countTypes K f c,D)∈base):(countTypes K f c,D)∈rest:=by
  obtain ⟨ls,ok,check⟩:=tab
  rcases check _ inBase with yes|no
  · exact yes
  obtain ⟨B,bm,bad⟩:=List.any_eq_true.mp no
  have valid:=ok B bm;rw [←C.shared,←C.leftSize,←C.rightSize,←C.pure,←C.otherPure] at valid
  have excl:=markerSound K C.owns C.prefers C.tight c B C.col C.row valid
  rw [C.shared,C.leftSize,C.rightSize,C.pure,C.otherPure,C.allocation] at excl
  exact (excl (of_decide_eq_true bad)).elim
end State
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.State.markerRows
