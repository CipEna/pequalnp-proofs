import PEqualNP.Research.L_meta_8101.L_meta_8101_P15SquareSixPairs
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15OwnerSaturation
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11BankA9
namespace Cached8101.Cross.BlockBudget.SquareSix
open SixCore (core)
open ProfileRoute (h)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1400000
def small:Item:=⟨2,2,1,2,2,1⟩
def large:Item:=⟨0,4,2,4,1,0⟩
theorem actualPair {K f S c} (C:State K f S c 6 9 9 2 2 0 D) (R:ProfileRoute K f c) (F:FreeRoute K f c R):
    ∃i j,i≠j ∧ pureSigns K f c={i,j} ∧ pureItem R F i=small ∧ pureItem R F j=large:=by
  classical
  obtain ⟨i,j,ne,pair⟩:=Finset.card_eq_two.mp C.pure
  have nil:mixed K f c=∅:=Finset.card_eq_zero.mp C.mixedSize
  have fit:=finiteActualPair K C.owns C.prefers c (bank:=BankA9.bound) (mode:=0) (by rw [C.leftSize];exact BankA9.checked)
    C.col C.row (fun s sm=>False.elim (Finset.notMem_empty s (nil ▸ sm))) (by rw [C.shared] <;> decide)
    (by rw [C.rightSize,C.shared] <;> decide) (by rw [C.allocation] <;> decide) (by rw [C.allocation] <;> decide)
    ne pair nil R F
  rw [C.shared,C.leftSize,C.rightSize,C.allocation] at fit
  have opt:=possible fit.1 fit.2.1 fit.2.2
  have dis {a b:Item} (ia:pureItem R F i=a) (jb:pureItem R F j=b)
      (na:a.n=0) (nb:b.n=0) (bad:¬30≤12+a.h*(6-a.h)+b.h*(6-b.h)):False:=by
    have imp:=noPurePrimary C R ne pair ((congrArg Item.n ia).trans na) ((congrArg Item.n jb).trans nb)
    apply bad;change 30≤12+(pureItem R F i).h*(6-(pureItem R F i).h)+(pureItem R F j).h*(6-(pureItem R F j).h) at imp
    rwa [ia,jb] at imp
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at opt
  rcases opt with h|h|h|h|h|h|h|h
  all_goals obtain ⟨ha,hb⟩:=h
  all_goals first | exact (dis ha hb rfl rfl (by decide)).elim |
    exact ⟨i,j,ne,pair,ha,hb⟩ | exact ⟨j,i,Ne.symm ne,pair.trans (Finset.pair_comm _ _),hb,ha⟩
end Cached8101.Cross.BlockBudget.SquareSix
#print axioms Cached8101.Cross.BlockBudget.SquareSix.actualPair
