import PEqualNP.Research.L_meta_8101.L_meta_8101_P15StateCuts
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15BothClosed
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10PureOnLarge
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Table9X9K7P1Q1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Table9X9K7P1Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Table9X9K7P1Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Table9X9K7P1Q4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Table9X9K7P2Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Typed9X9K7P2Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Table9X9K7P2Q3
namespace Cached8101.Cross.BlockBudget.P15Family7X9
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
def rows:Nat→Nat→List (TypeCount×Caps)
 | 2,2 => P15Typed9X9K7P2Q2.rest
 | _,_ => []
theorem checked {K f S c p q m D} (C:State K f S c 7 9 9 p q m D) (sort:p≤q) (e:edges (core K.A K.B c) (core K.A K.B (!c))=14):
    (countTypes K f c,D)∈rows p q:=by
  have big:0<(paired f).card:=by rw [C.shared];decide
  have l:=positivePure K C.owns C.prefers c big;rw [C.pure] at l
  have r:=positivePure K C.owns C.prefers (!c) big;rw [C.otherPure] at r
  have all:=partsCount K C.owns c;rw [C.shared,C.pure,C.otherPure,C.mixedSize] at all
  have pcs:p=1 ∨ p=2 :=by omega
  rcases pcs with rfl|rfl
  · have qcs:q=1 ∨ q=2 ∨ q=3 ∨ q=4 :=by omega
    rcases qcs with rfl|rfl|rfl|rfl
    · have mm:m=3 :=by omega
      subst m
      have base:=C.baseRows Next99K7P1Q1.checked e
      exact (List.not_mem_nil base).elim
    · have mm:m=2 :=by omega
      subst m
      have base:=C.baseRows Next99K7P1Q2.checked e
      exact (List.not_mem_nil base).elim
    · have mm:m=1 :=by omega
      subst m
      have base:=C.baseRows Next99K7P1Q3.checked e
      exact (List.not_mem_nil base).elim
    · have mm:m=0 :=by omega
      subst m
      have base:=C.baseRows Next99K7P1Q4.checked e
      exact (List.not_mem_nil base).elim
  · have qcs:q=2 ∨ q=3 :=by omega
    rcases qcs with rfl|rfl
    · have mm:m=1 :=by omega
      subst m
      have base:=C.baseRows Next99K7P2Q2.checked e
      exact C.typeRows P15Typed9X9K7P2Q2.checked base
    · have mm:m=0 :=by omega
      subst m
      have base:=C.baseRows Next99K7P2Q3.checked e
      exact (List.not_mem_nil base).elim
end Cached8101.Cross.BlockBudget.P15Family7X9
#print axioms Cached8101.Cross.BlockBudget.P15Family7X9.checked
