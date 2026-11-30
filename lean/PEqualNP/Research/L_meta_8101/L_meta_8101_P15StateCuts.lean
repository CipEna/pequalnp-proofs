import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Context
namespace Cached8101.Cross.BlockBudget.State
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 800000
variable {K f S c k a b p q m D} (C:State K f S c k a b p q m D)
include C
theorem baseRows {base e} (tab:Table base k a b p q m 4 4 e) (total:edges (core K.A K.B c) (core K.A K.B (!c))=e):D∈base:=
  C.allocation ▸ applyTable K C.owns C.prefers C.tight c tab C.shared C.leftSize C.rightSize C.pure C.otherPure C.mixedSize C.col C.row total
theorem typeRows {rest base} (tab:TypesTable rest base k a b p q m 4 4) (inBase:D∈base):
    (countTypes K f c,D)∈rest:=by
  have z:=typesApply K C.owns C.prefers C.tight c tab C.shared C.leftSize C.rightSize C.pure C.otherPure C.mixedSize C.col C.row
    (by rwa [C.allocation])
  rwa [C.allocation] at z
theorem zeroType (zero:m=0):countTypes K f c=⟨0,0,0⟩:=by
  obtain ⟨l,r,b,eq⟩:∃l r b,countTypes K f c=⟨l,r,b⟩:=by cases countTypes K f c;exact ⟨_,_,_,rfl⟩
  have size:=typeTotal K f c;rw [eq,C.mixedSize,zero] at size
  change l+r+b=0 at size;rw [eq];congr 1 <;> omega
theorem zeroRows {base:List Caps} (no:m=0) (inBase:D∈base):
    (countTypes K f c,D)∈base.map (fun d=>((⟨0,0,0⟩:TypeCount),d)):=by
  rw [C.zeroType no];exact List.mem_map.mpr ⟨D,inBase,rfl⟩
end Cached8101.Cross.BlockBudget.State
#print axioms Cached8101.Cross.BlockBudget.State.typeRows
