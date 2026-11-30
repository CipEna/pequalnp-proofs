import PEqualNP.Research.L_meta_8101.L_meta_8101_P17SquarePhysical
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17SquareAlts
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17FringeSpike
namespace Cached8101.Cross.BlockBudget.Cert17
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns paired mixed actual countTypes
set_option maxHeartbeats 1500000
def testRow (k:Nat) (D:Caps):Prop:=D∈denied k ∨ D.flip∈denied k ∨ D∈squareCrossShapes k ∨
  k=6 ∧ (D=⟨8,2,2,3⟩ ∨ D=⟨10,1,1,3⟩ ∨ D=SqBare17.spikeD)
instance (k D):Decidable (testRow k D):=by unfold testRow;infer_instance

theorem squareWindow (K:Candidate) {f S c} (ho:∀v,Owns K.A K.B v (f v))
    (pref:PrefersSingles K.A K.B f) (tight:Matching.TightSet K (paired f).card S)
    (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15):
    (pureSigns K f c).card=2 ∧ (pureSigns K f (!c)).card=2 ∧
    ((paired f).card=6 ∨ (paired f).card=7) ∧ actual K f c∈squareCrossShapes (paired f).card:=by
  obtain ⟨p,q,signs,mem⟩:=squareBoth K ho pref tight a b e
  refine ⟨p,q,signs,?_⟩
  obtain ⟨lhs,rhs⟩:=physicalBoth K ho pref tight a b rfl signs p q mem
  have opt:testRow (paired f).card (actual K f c):=by
    rcases signs with h|h <;> rw [h] at mem ⊢
    · exact (by decide +kernel : ∀v∈squareRows 6,testRow 6 v.2) _ mem
    · exact (by decide +kernel : ∀v∈squareRows 7,testRow 7 v.2) _ mem
  rcases opt with no|no|yes|⟨six,h⟩
  · exact (deniedProfile signs no lhs).elim
  · exact (deniedProfile signs no rhs).elim
  · exact yes
  have ct:=partsCount K ho c
  have zero:(mixed K f c).card=0:=by omega
  rcases h with eight|ten|spike
  · have bad:=SqBare17.joint ho pref six a b p q zero eight rfl SqBare17.layered8
    exact False.elim ((by decide : ¬ 6+5≤8+2) bad)
  · have bad:=SqBare17.joint ho pref six a b p q zero ten rfl SqBare17.layered10
    exact False.elim ((by decide : ¬ 6+6≤10+1) bad)
  · exact (SqBare17.spikeImpossible ho pref six a b p q zero spike e).elim
end Cached8101.Cross.BlockBudget.Cert17
#print axioms Cached8101.Cross.BlockBudget.Cert17.squareWindow
