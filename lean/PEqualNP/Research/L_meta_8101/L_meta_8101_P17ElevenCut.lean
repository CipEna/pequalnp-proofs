import PEqualNP.Research.L_meta_8101.L_meta_8101_P17NamedShore
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Bank
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17FourProfiles
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16ClearTriangle
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16ElevenParity
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeLimit

namespace Cached8101.Cross.BlockBudget.Cert17
open SixCore (core coreMem)
attribute [local irreducible] core near vertices pureSigns mixed countTypes actual paired
set_option maxHeartbeats 1200000

/-- The checked four-profile list contains the actual clients and holders of the two
pure signs and the mixed sign, for any blocked backup route on the nine shore. -/
theorem actualFour {K f S c} (C:State K f S c 8 9 11 2 3 1 D)
    (ty:countTypes K f c=⟨0,0,1⟩)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15)
    (R:ProfileRoute K f c) (F:FreeRoute K f c R) {i j u}
    (ne:i≠j) (pair:pureSigns K f c={i,j}) (one:mixed K f c={u}):
    (pureItem R F i,pureItem R F j,mixItem R F u)∈profiles:=by
  obtain ⟨col,row,_⟩:=elevenDegrees (c:=c)
    (fun _ m=>mem_sameColor.mpr (coreMem.mp m).1) (fun _ m=>mem_sameColor.mpr (coreMem.mp m).1)
    C.leftSize C.rightSize e
  have mode:Allowed K f c 1:=by
    have h:=(modeBounds K C.owns C.prefers C.tight c).1
    rw [ty] at h
    exact h
  have bo:BankOK ThreeBank.bound (core K.A K.B c).card 8 3 3 10 4:=by rw [C.leftSize];exact bankChecked
  obtain ⟨hr,hs,hl,fit⟩:=Three.namedFiniteShore K C.owns C.prefers c bo col row mode C.shared.le
    (by rw [C.rightSize,C.shared] <;> decide) (by rw [C.allocation] <;> decide) (by rw [C.allocation] <;> decide) ne pair one R F
  rw [C.shared,C.leftSize,C.allocation] at hr hs
  rw [C.shared,C.allocation] at hl
  rw [C.shared,C.leftSize,C.rightSize,C.allocation] at fit
  exact fourProfiles hr hs hl fit

theorem elevenLastImpossible {K f S c} (C:State K f S c 8 9 11 2 3 1 D)
    (ty:countTypes K f c=⟨0,0,1⟩)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15):False:=by
  classical
  obtain ⟨R⟩:=getProfile K C.owns C.prefers c
  obtain ⟨F⟩:=blockedFreeRoute K C.owns C.prefers R
  obtain ⟨i,j,ne,pair⟩:=Finset.card_eq_two.mp C.pure
  obtain ⟨u,one⟩:=Finset.card_eq_one.mp C.mixedSize
  obtain ⟨hi,hj,hu⟩:=consequences (actualFour C ty e R F ne pair one)
  apply clearTriangleSpill C e R F
  · intro s sm
    simp only [pair,Finset.mem_insert,Finset.mem_singleton] at sm
    rcases sm with rfl|rfl
    · exact (show F.t s=3 from hi).ge
    · exact (show F.t s=3 from hj).ge
  · intro s sm
    rw [one,Finset.mem_singleton] at sm
    subst s
    exact hu
end Cached8101.Cross.BlockBudget.Cert17

#print axioms Cached8101.Cross.BlockBudget.Cert17.actualFour
#print axioms Cached8101.Cross.BlockBudget.Cert17.elevenLastImpossible
