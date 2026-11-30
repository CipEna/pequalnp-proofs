import PEqualNP.Research.L_meta_8101.L_meta_8101_P14FringeDemand
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Frontiers
namespace Cached8101.Cross.BlockBudget
open SixCore (core taggedInCore)
attribute [local irreducible] core near pureSigns vertices
set_option maxHeartbeats 800000
def demandBound (u k p:Nat) (D:Caps):Prop:=(u-D.w)*(k-D.y-3*(p-1))≤D.x
instance (u k p D):Decidable (demandBound u k p D):=by unfold demandBound;infer_instance
def frontierAfter (b:Nat):List Caps:=(frontList b).filter fun d=>decide (demandBound 1 8 3 d ∧ demandBound (b-8) 8 3 d.flip)

theorem frontierShrink (K:Candidate) {f} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (c:Bool) {b} (k:(paired f).card=8) (p:(pureSigns K f c).card=3) (q:(pureSigns K f (!c)).card=3)
    (a:(core K.A K.B c).card=9) (bb:(core K.A K.B (!c)).card=b) (pick:b=9 ∨ b=10)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=9+b-4):actual K f c∈frontierAfter b:=by
  have m:(mixed K f c).card=0:=by have h:=partsCount K ho c;omega
  have m':(mixed K f (!c)).card=0:=by rw [mixed_swap];exact m
  have size (d:Bool):(fringe K f d).card=(core K.A K.B d).card-(paired f).card:=by
    unfold fringe;rw [Finset.card_sdiff_of_subset (taggedInCore ho pref d),taggedCount ho]
  have left:=fringeDemand K ho pref c m
  have right:=fringeDemand K ho pref (!c) m'
  dsimp only at left right
  rw [size,k,p,a] at left
  rw [size,k,q,bb,actualFlip] at right
  apply List.mem_filter.mpr
  exact ⟨frontierEight K ho pref c k p q a bb pick e,decide_eq_true ⟨left,right⟩⟩

theorem otherFrontierCounts:(frontierAfter 9).Nodup ∧ (frontierAfter 10).Nodup ∧
    (frontierAfter 9).length=4 ∧ (frontierAfter 10).length=15 ∧
    ((frontList 9).filter (fun d=>decide (d∉frontierAfter 9)))=[⟨14,0,0,0⟩] ∧
    ((frontList 10).filter (fun d=>decide (d∉frontierAfter 10)))=
      [⟨15,0,0,0⟩,⟨14,0,0,1⟩,⟨14,0,1,0⟩,⟨14,1,0,0⟩,⟨13,1,1,0⟩]:=by decide +kernel
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.frontierShrink
#print axioms Cached8101.Cross.BlockBudget.otherFrontierCounts

