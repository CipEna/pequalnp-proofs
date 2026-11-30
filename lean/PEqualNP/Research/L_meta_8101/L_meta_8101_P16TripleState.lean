import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16ElevenGeometry
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16LocalOmission
namespace Cached8101.Cross.BlockBudget.State
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 800000
variable {K f S c k a b p q m D} (C:State K f S c k a b p q m D)
include C
theorem base3 {base e} (col:∀v∈core K.A K.B (!c),degree (core K.A K.B c) v≤3) (row:∀v∈core K.A K.B c,degree (core K.A K.B (!c)) v≤3) (tab:Table base k a b p q m 3 3 e) (total:edges (core K.A K.B c) (core K.A K.B (!c))=e):D∈base:=
  C.allocation ▸ applyTable K C.owns C.prefers C.tight c tab C.shared C.leftSize C.rightSize C.pure C.otherPure C.mixedSize col row total
theorem type3 {rest base} (col:∀v∈core K.A K.B (!c),degree (core K.A K.B c) v≤3) (row:∀v∈core K.A K.B c,degree (core K.A K.B (!c)) v≤3) (tab:TypesTable rest base k a b p q m 3 3) (inBase:D∈base):
    (countTypes K f c,D)∈rest:=by
  have z:=typesApply K C.owns C.prefers C.tight c tab C.shared C.leftSize C.rightSize C.pure C.otherPure C.mixedSize col row
    (by rwa [C.allocation])
  rwa [C.allocation] at z
theorem marker3 {rest base} (col:∀v∈core K.A K.B (!c),degree (core K.A K.B c) v≤3) (row:∀v∈core K.A K.B c,degree (core K.A K.B (!c)) v≤3) (tab:MarkerTable rest base k a b p q 3 3)
    (inBase:(countTypes K f c,D)∈base):(countTypes K f c,D)∈rest:=by
  obtain ⟨ls,ok,check⟩:=tab
  rcases check _ inBase with yes|no
  · exact yes
  obtain ⟨B,bm,bad⟩:=List.any_eq_true.mp no
  have valid:=ok B bm;rw [←C.shared,←C.leftSize,←C.rightSize,←C.pure,←C.otherPure] at valid
  have excl:=markerSound K C.owns C.prefers C.tight c B col row valid
  rw [C.shared,C.leftSize,C.rightSize,C.pure,C.otherPure,C.allocation] at excl
  exact (excl (of_decide_eq_true bad)).elim
end Cached8101.Cross.BlockBudget.State

namespace Cached8101.Cross.BlockBudget
open SixCore (core coreMem)
attribute [local irreducible] core near vertices pureSigns
theorem pairOnUnique {K f S c k a b q m D} (C:State K f S c k a b 1 q m D)
    (col:∀v∈core K.A K.B (!c),degree (core K.A K.B c) v≤3) (ty:countTypes K f c=⟨0,0,1⟩):a≤8:=by
  classical
  have live:∃s∈mixed K f c,0<ProfileRoute.h K f c s:=by
    by_contra! none
    have sum:(countTypes K f c).b=0:=Finset.sum_eq_zero (fun s sm=>by
      change pairTag (ProfileRoute.h K f c s) (ProfileRoute.h K f (!c) s)=0
      simp [pairTag,Nat.eq_zero_of_le_zero (none s sm)])
    rw [ty] at sum;contradiction
  obtain ⟨s,sm,hs⟩:=live
  have thin:=(modeBounds K C.owns C.prefers C.tight c).1;rw [ty] at thin
  rw [←C.leftSize];exact singlePureThin C.owns C.prefers (by decide : 1≤3) col C.pure thin sm hs
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.pairOnUnique
