import PEqualNP.Research.L_meta_8101.L_meta_8101_P15AllFrontiers
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeLimit
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11BankA9
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11BankA10
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Projected07
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Projected10
namespace Cached8101.Cross.BlockBudget.P15ProjectedCuts9
open SixCore (core)
open P15Front (Entry)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 2000000
def cuts:List Entry:=[
  (7,2,2,⟨0,0,1⟩,⟨9,2,2,1⟩),
  (7,2,2,⟨0,0,1⟩,⟨11,1,1,1⟩)]
theorem noCut {K f S c k p q m D} (C:State K f S c k 9 9 p q m D):
  (k,p,q,countTypes K f c,D)∉cuts:=by
  intro h; simp only [cuts,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  have parts:=partsCount K C.owns c;rw [C.shared,C.pure,C.otherPure,C.mixedSize] at parts
  rcases h with h|h
  · obtain ⟨rfl,rfl,rfl,ty,rfl⟩:=h
    have mm:m=1:=by omega
    subst m
    have allowed:=(modeBounds K C.owns C.prefers C.tight c).1;rw [ty] at allowed
    exact C.byInteger allowed BankA9.checked (by decide) P15Projected07.checked
  · obtain ⟨rfl,rfl,rfl,ty,rfl⟩:=h
    have mm:m=1:=by omega
    subst m
    have allowed:=(modeBounds K C.owns C.prefers C.tight c).1;rw [ty] at allowed
    exact C.byInteger allowed BankA9.checked (by decide) P15Projected10.checked
end Cached8101.Cross.BlockBudget.P15ProjectedCuts9
#print axioms Cached8101.Cross.BlockBudget.P15ProjectedCuts9.noCut
