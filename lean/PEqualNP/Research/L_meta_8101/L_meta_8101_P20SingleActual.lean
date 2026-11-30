import PEqualNP.Research.L_meta_8101.L_meta_8101_P20SingleNumbers
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20SingleModel
namespace Cached8101.Cross.BlockBudget.Owners20.Single
open ProfileRoute (h v)
attribute [local irreducible] vertices near pureSigns
set_option maxHeartbeats 1400000
theorem actualProfile {K f c q r} (R:ProfileRoute K f c) (ho:∀u,Owns K.A K.B u (f u))
    (pref:PrefersSingles K.A K.B f) (k:(paired f).card=8) (pure:(pureSigns K f c).card=3)
    (empty:mixed K f c=∅) (qu:fringe K f c={q}) (ru:fringe K f (!c)={r}):
    produced (actual K f c) (signature K f c r):=by
  classical
  obtain ⟨i,j,t,ij,it,jt,tri⟩:=Finset.card_eq_three.mp pure
  let row (s:OperandId 20):Row:=⟨R.n s,h K f c s,v K f c s⟩
  have okay (s):law (row s):=by
    obtain ⟨le,cap,one,two⟩:=R.holdBounds ho pref (d:=5) (fun y _=>maxDegree _ y) s
    have bound:h K f c s≤8:=(Finset.card_le_card Finset.inter_subset_left).trans_eq ((taggedCount ho c).trans k)
    have bound':v K f c s≤1:=by
      apply (Finset.card_le_card (Finset.inter_subset_left:(fringeHeld K f c s)⊆fringe K f c)).trans
      rw [qu,Finset.card_singleton]
    exact ⟨cap,bound,bound',le,one,two⟩
  have X:unpairedCoreSigns K f c={f r}:=by
    change (fringe K f (!c)).image f=_; rw [ru,Finset.image_singleton]
  have three (g:OperandId 20→Nat):(∑s∈pureSigns K f c,g s)=g i+g j+g t:=by
    simp [tri,ij,it,jt,Nat.add_assoc]
  have parts (g:OperandId 20→Nat):(∑s∈labelsAll K f c,g s)=g i+g j+g t+g (f r):=by
    rw [sumParts,three,empty,X,Finset.sum_empty,Nat.add_zero,Finset.sum_singleton]
  have ns:=R.toPacking.groupSum
  change (∑s∈labelsAll K f c,R.n s)=(tagged f c).card at ns
  rw [parts,taggedCount ho,k] at ns
  obtain ⟨en,ex⟩:=R.totalCharges
  rw [parts] at en ex
  obtain ⟨tn,fn⟩:=pureNeeds K ho pref c
  rw [three,taggedCount ho,k] at tn
  rw [three,qu,Finset.card_singleton] at fn
  refine ⟨row i,row j,row t,row (f r),okay _,okay _,okay _,okay _,⟨ns,tn,fn,en,ex⟩,?_⟩
  unfold signature score
  simp only [three,row]
end Cached8101.Cross.BlockBudget.Owners20.Single
#print axioms Cached8101.Cross.BlockBudget.Owners20.Single.actualProfile
