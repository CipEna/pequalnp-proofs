import PEqualNP.Research.L_meta_8101.L_meta_8101_P15StateCuts
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15BothClosed
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10PureOnLarge
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Table9X10K8P1Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Table9X10K8P1Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Table9X10K8P1Q4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Table9X10K8P1Q5
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Table9X10K8P2Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Typed9X10K8P2Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Table9X10K8P2Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Typed9X10K8P2Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Table9X10K8P2Q4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Table9X10K8P3Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Table9X10K8P4Q2
namespace Cached8101.Cross.BlockBudget.P15Family8X10
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
def rows:Nat→Nat→List (TypeCount×Caps)
 | 2,2 => P15Typed9X10K8P2Q2.rest
 | 2,3 => P15Typed9X10K8P2Q3.rest
 | _,_ => []
theorem checked {K f S c p q m D} (C:State K f S c 8 9 10 p q m D) (e:edges (core K.A K.B c) (core K.A K.B (!c))=15):
    (countTypes K f c,D)∈rows p q:=by
  have big:0<(paired f).card:=by rw [C.shared];decide
  have l:=positivePure K C.owns C.prefers c big;rw [C.pure] at l
  have r:=positivePure K C.owns C.prefers (!c) big;rw [C.otherPure] at r
  have all:=partsCount K C.owns c;rw [C.shared,C.pure,C.otherPure,C.mixedSize] at all
  have two:=twoOnLargeCore K C.owns C.prefers C.tight (!c) C.rightSize.ge (by rw [C.shared];decide)
  rw [C.otherPure] at two
  have pcs:p=1 ∨ p=2 ∨ p=3 ∨ p=4 :=by omega
  rcases pcs with rfl|rfl|rfl|rfl
  · have qcs:q=2 ∨ q=3 ∨ q=4 ∨ q=5 :=by omega
    rcases qcs with rfl|rfl|rfl|rfl
    · have mm:m=3 :=by omega
      subst m
      have base:=C.baseRows Next910K8P1Q2.checked e
      exact (List.not_mem_nil base).elim
    · have mm:m=2 :=by omega
      subst m
      have base:=C.baseRows Next910K8P1Q3.checked e
      exact (List.not_mem_nil base).elim
    · have mm:m=1 :=by omega
      subst m
      have base:=C.baseRows Next910K8P1Q4.checked e
      exact (List.not_mem_nil base).elim
    · have mm:m=0 :=by omega
      subst m
      have base:=C.baseRows Next910K8P1Q5.checked e
      exact (List.not_mem_nil base).elim
  · have qcs:q=2 ∨ q=3 ∨ q=4 :=by omega
    rcases qcs with rfl|rfl|rfl
    · have mm:m=2 :=by omega
      subst m
      have base:=C.baseRows Next910K8P2Q2.checked e
      exact C.typeRows P15Typed9X10K8P2Q2.checked base
    · have mm:m=1 :=by omega
      subst m
      have base:=C.baseRows Next910K8P2Q3.checked e
      exact C.typeRows P15Typed9X10K8P2Q3.checked base
    · have mm:m=0 :=by omega
      subst m
      have base:=C.baseRows Next910K8P2Q4.checked e
      exact (List.not_mem_nil base).elim
  · have qcs:q=2 ∨ q=3 :=by omega
    rcases qcs with rfl|rfl
    · have mm:m=1 :=by omega
      subst m
      have base:=C.baseRows Next910K8P3Q2.checked e
      exact (List.not_mem_nil base).elim
    · have mm:m=0 :=by omega
      subst m
      have low:=bothClosed K C.owns C.prefers C.shared C.pure C.otherPure C.leftSize C.rightSize (by decide : 10=9 ∨ 10=10)
      omega
  · have qcs:q=2 :=by omega
    rcases qcs with rfl
    · have mm:m=0 :=by omega
      subst m
      have base:=C.baseRows Next910K8P4Q2.checked e
      exact (List.not_mem_nil base).elim
end Cached8101.Cross.BlockBudget.P15Family8X10
#print axioms Cached8101.Cross.BlockBudget.P15Family8X10.checked
