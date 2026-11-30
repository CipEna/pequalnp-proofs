import PEqualNP.Research.L_meta_8101.L_meta_8101_P13OpenFork
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13SixPaired
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13SquareView
namespace Cached8101.Cross.BlockBudget
open SixCore (core taggedInCore coreMem)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 1600000
theorem sixImpossible (K:Candidate) {f S} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (c:Bool) (k:(paired f).card=6)
    (a:(core K.A K.B c).card=10) (b:(core K.A K.B (!c)).card=10) (e:edges (core K.A K.B c) (core K.A K.B (!c))=15)
    (pr:SquarePairs K f c):False:=by
  obtain ⟨pp,qq⟩:=pr
  obtain ⟨col,row⟩:=square15Degrees K c a b e
  have parts:=partsCount K ho c
  let C:State K f S c 6 10 10 2 2 0 (actual K f c):=⟨ho,pref,tight,k,a,b,pp,qq,by omega,rfl,fun i im=>(col i im).trans (by decide),fun i im=>(row i im).trans (by decide)⟩
  obtain ⟨eq,F,ff⟩:=sixPaired C e
  have rev:edges (core K.A K.B (!c)) (core K.A K.B (!(!c)))=15:=by simpa only [Bool.not_not,symmetric (core K.A K.B (!c)) (core K.A K.B c)] using e
  obtain ⟨_,G,gg⟩:=sixPaired C.flip rev
  have arms {d} (H:Shore K f d) (h:patternSix H):H.TwoArms:=by
    change Bin.mk _ _ _=Bin.mk 2 2 0 at h
    exact ⟨congrArg Bin.n h,congrArg Bin.a h,congrArg Bin.b h⟩
  have other:∃G:FringeView (tagged f (!c)) (tagged f c) (fringe K f (!c)) (fringe K f c),G.TwoArms:=by
    cases c <;> exact ⟨G,arms G gg⟩
  obtain ⟨G,g⟩:=other
  exact noDualArms (fun _ m=>mem_sameColor.mpr (coreMem.mp m).1) (fun _ m=>mem_sameColor.mpr (coreMem.mp m).1)
    (taggedInCore ho pref c) (taggedInCore ho pref (!c)) a b e F G (arms F ff) g
    ((taggedCount ho c).trans k) ((taggedCount ho (!c)).trans k) (congrArg Caps.z eq) (congrArg Caps.x eq) (congrArg Caps.w eq) row
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.sixImpossible

