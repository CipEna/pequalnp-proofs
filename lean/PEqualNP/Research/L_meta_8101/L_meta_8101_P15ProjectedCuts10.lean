import PEqualNP.Research.L_meta_8101.L_meta_8101_P15AllFrontiers
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeLimit
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11BankA9
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11BankA10
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Projected22
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Projected26
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Projected19
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Projected35
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Projected40
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Projected41
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Projected43
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Projected44
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Projected45
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Projected46
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Projected48
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Projected49
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Projected50
namespace Cached8101.Cross.BlockBudget.P15ProjectedCuts10
open SixCore (core)
open P15Front (Entry)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 2000000
def cuts:List Entry:=[
  (6,2,2,⟨0,0,0⟩,⟨5,4,3,3⟩),
  (6,2,2,⟨0,0,0⟩,⟨5,5,3,2⟩),
  (6,2,2,⟨0,0,0⟩,⟨7,3,3,2⟩),
  (7,2,2,⟨0,0,1⟩,⟨9,2,2,2⟩),
  (7,2,2,⟨0,0,1⟩,⟨10,2,1,2⟩),
  (7,2,2,⟨0,0,1⟩,⟨10,2,2,1⟩),
  (7,2,2,⟨0,0,1⟩,⟨10,3,1,1⟩),
  (7,2,2,⟨0,0,1⟩,⟨11,1,1,2⟩),
  (7,2,2,⟨0,0,1⟩,⟨11,1,2,1⟩),
  (7,2,2,⟨0,0,1⟩,⟨11,2,1,1⟩),
  (7,2,2,⟨0,1,0⟩,⟨9,1,3,2⟩),
  (7,2,3,⟨0,0,0⟩,⟨9,1,3,2⟩),
  (7,2,3,⟨0,0,0⟩,⟨10,0,4,1⟩)]
theorem noCut {K f S c k p q m D} (C:State K f S c k 9 10 p q m D):
  (k,p,q,countTypes K f c,D)∉cuts:=by
  intro h; simp only [cuts,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  have parts:=partsCount K C.owns c;rw [C.shared,C.pure,C.otherPure,C.mixedSize] at parts
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h
  · obtain ⟨rfl,rfl,rfl,ty,rfl⟩:=h
    have mm:m=0:=by omega
    subst m
    have allowed:=(modeBounds K C.owns C.prefers C.tight c).2;rw [ty] at allowed
    exact C.flip.byInteger allowed BankA10.checked (by decide) P15Projected22.checked
  · obtain ⟨rfl,rfl,rfl,ty,rfl⟩:=h
    have mm:m=0:=by omega
    subst m
    have allowed:=(modeBounds K C.owns C.prefers C.tight c).2;rw [ty] at allowed
    exact C.flip.byInteger allowed BankA10.checked (by decide) P15Projected26.checked
  · obtain ⟨rfl,rfl,rfl,ty,rfl⟩:=h
    have mm:m=0:=by omega
    subst m
    have allowed:=(modeBounds K C.owns C.prefers C.tight c).2;rw [ty] at allowed
    exact C.flip.byInteger allowed BankA10.checked (by decide) P15Projected19.checked
  · obtain ⟨rfl,rfl,rfl,ty,rfl⟩:=h
    have mm:m=1:=by omega
    subst m
    have allowed:=(modeBounds K C.owns C.prefers C.tight c).2;rw [ty] at allowed
    exact C.flip.byInteger allowed BankA10.checked (by decide) P15Projected35.checked
  · obtain ⟨rfl,rfl,rfl,ty,rfl⟩:=h
    have mm:m=1:=by omega
    subst m
    have allowed:=(modeBounds K C.owns C.prefers C.tight c).1;rw [ty] at allowed
    exact C.byInteger allowed BankA9.checked (by decide) P15Projected40.checked
  · obtain ⟨rfl,rfl,rfl,ty,rfl⟩:=h
    have mm:m=1:=by omega
    subst m
    have allowed:=(modeBounds K C.owns C.prefers C.tight c).2;rw [ty] at allowed
    exact C.flip.byInteger allowed BankA10.checked (by decide) P15Projected41.checked
  · obtain ⟨rfl,rfl,rfl,ty,rfl⟩:=h
    have mm:m=1:=by omega
    subst m
    have allowed:=(modeBounds K C.owns C.prefers C.tight c).1;rw [ty] at allowed
    exact C.byInteger allowed BankA9.checked (by decide) P15Projected43.checked
  · obtain ⟨rfl,rfl,rfl,ty,rfl⟩:=h
    have mm:m=1:=by omega
    subst m
    have allowed:=(modeBounds K C.owns C.prefers C.tight c).2;rw [ty] at allowed
    exact C.flip.byInteger allowed BankA10.checked (by decide) P15Projected44.checked
  · obtain ⟨rfl,rfl,rfl,ty,rfl⟩:=h
    have mm:m=1:=by omega
    subst m
    have allowed:=(modeBounds K C.owns C.prefers C.tight c).2;rw [ty] at allowed
    exact C.flip.byInteger allowed BankA10.checked (by decide) P15Projected45.checked
  · obtain ⟨rfl,rfl,rfl,ty,rfl⟩:=h
    have mm:m=1:=by omega
    subst m
    have allowed:=(modeBounds K C.owns C.prefers C.tight c).2;rw [ty] at allowed
    exact C.flip.byInteger allowed BankA10.checked (by decide) P15Projected46.checked
  · obtain ⟨rfl,rfl,rfl,ty,rfl⟩:=h
    have mm:m=1:=by omega
    subst m
    have allowed:=(modeBounds K C.owns C.prefers C.tight c).2;rw [ty] at allowed
    exact C.flip.byInteger allowed BankA10.checked (by decide) P15Projected48.checked
  · obtain ⟨rfl,rfl,rfl,ty,rfl⟩:=h
    have mm:m=0:=by omega
    subst m
    have allowed:=(modeBounds K C.owns C.prefers C.tight c).1;rw [ty] at allowed
    exact C.byInteger allowed BankA9.checked (by decide) P15Projected49.checked
  · obtain ⟨rfl,rfl,rfl,ty,rfl⟩:=h
    have mm:m=0:=by omega
    subst m
    have allowed:=(modeBounds K C.owns C.prefers C.tight c).1;rw [ty] at allowed
    exact C.byInteger allowed BankA9.checked (by decide) P15Projected50.checked
end Cached8101.Cross.BlockBudget.P15ProjectedCuts10
#print axioms Cached8101.Cross.BlockBudget.P15ProjectedCuts10.noCut
