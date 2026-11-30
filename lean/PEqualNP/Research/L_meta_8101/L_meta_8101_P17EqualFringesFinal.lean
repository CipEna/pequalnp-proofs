import PEqualNP.Research.L_meta_8101.L_meta_8101_P17SeparatePair
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17SquareWindowFinal
namespace Cached8101.Cross.BlockBudget.Cert17
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns paired mixed actual
set_option maxHeartbeats 1300000
def finalShapes (k:Nat):List Caps:=if k=6 then [⟨6,3,3,3⟩,⟨7,3,3,2⟩,⟨12,0,0,3⟩] else
  if k=7 then [⟨10,2,2,1⟩,⟨11,1,1,2⟩,⟨12,1,1,1⟩] else []
theorem exactSquare (K:Candidate) {f S c} (ho:∀v,Owns K.A K.B v (f v))
    (pref:PrefersSingles K.A K.B f) (tight:Matching.TightSet K (paired f).card S)
    (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15):
    (pureSigns K f c).card=2 ∧ (pureSigns K f (!c)).card=2 ∧
    ((paired f).card=6 ∨ (paired f).card=7) ∧ actual K f c∈finalShapes (paired f).card ∧
    (actual K f c).x=(actual K f c).y:=by
  obtain ⟨p,q,signs,mem⟩:=squareWindow K ho pref tight a b e
  refine ⟨p,q,signs,?_⟩
  rcases signs with k|k <;> rw [k] at mem ⊢
  · have remain (D) (m:D∈squareCrossShapes 6):D=SqBare17.asym ∨ D=SqBare17.twin ∨ (D∈finalShapes 6 ∧ D.x=D.y):=
      (by decide +kernel : ∀v∈squareCrossShapes 6,v=SqBare17.asym ∨ v=SqBare17.twin ∨ (v∈finalShapes 6 ∧ v.x=v.y)) D m
    rcases remain _ mem with h|h|yes
    · have sum:=partsCount K ho c
      exact (SqBare17.excludedAsym ho pref k a b p q (by omega) h).elim
    · have sum:=partsCount K ho c
      have n:(mixed K f c).card=0:=by omega
      have op:actual K f (!c)=SqBare17.asym:=(actualFlip K f c).trans (congrArg Caps.flip h)
      exact (SqBare17.excludedAsym ho pref k b (by simpa only [Bool.not_not] using a) q
        (by simpa only [Bool.not_not] using p) (by rwa [mixed_swap]) op).elim
    · exact yes
  · exact (by decide +kernel : ∀D∈squareCrossShapes 7,D∈finalShapes 7 ∧ D.x=D.y) _ mem
theorem occupiedSquare (K:Candidate) {f S c} (ho:∀v,Owns K.A K.B v (f v))
    (pref:PrefersSingles K.A K.B f) (tight:Matching.TightSet K (paired f).card S)
    (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15):
    countTypes K f c=⟨0,0,(paired f).card-6⟩:=by
  obtain ⟨_,_,signs,mem⟩:=squareBoth K ho pref tight a b e
  rcases signs with h|h <;> rw [h] at mem ⊢
  · exact (by decide +kernel : ∀v∈squareRows 6,v.1=⟨0,0,6-6⟩) _ mem
  · exact (by decide +kernel : ∀v∈squareRows 7,v.1=⟨0,0,7-6⟩) _ mem
end Cached8101.Cross.BlockBudget.Cert17
#print axioms Cached8101.Cross.BlockBudget.Cert17.exactSquare
