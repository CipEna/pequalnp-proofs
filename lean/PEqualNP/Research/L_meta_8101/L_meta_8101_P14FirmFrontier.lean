import PEqualNP.Research.L_meta_8101.L_meta_8101_P14AllTags
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14OtherFrontiers
namespace Cached8101.Cross.BlockBudget
open SixCore (core taggedInCore)
attribute [local irreducible] core near pureSigns vertices
set_option maxHeartbeats 800000
def allTagRule (u k p:Nat) (D:Caps):Prop:=D.y≤2 → (u-D.w)*(k-3*(p-1))≤D.x
instance (u k p D):Decidable (allTagRule u k p D):=by unfold allTagRule;infer_instance
def frontierFinal (b:Nat):List Caps:=(frontierAfter b).filter fun d=>decide (allTagRule 1 8 3 d ∧ allTagRule (b-8) 8 3 d.flip)

theorem frontierFirm (K:Candidate) {f} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (c:Bool) {b} (k:(paired f).card=8) (p:(pureSigns K f c).card=3) (q:(pureSigns K f (!c)).card=3)
    (a:(core K.A K.B c).card=9) (bb:(core K.A K.B (!c)).card=b) (pick:b=9 ∨ b=10)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=9+b-4):actual K f c∈frontierFinal b:=by
  have m:(mixed K f c).card=0:=by have h:=partsCount K ho c;omega
  have m':(mixed K f (!c)).card=0:=by rw [mixed_swap];exact m
  have size (d:Bool):(fringe K f d).card=(core K.A K.B d).card-(paired f).card:=by
    unfold fringe;rw [Finset.card_sdiff_of_subset (taggedInCore ho pref d),taggedCount ho]
  have rule (d:Bool) (no:(mixed K f d).card=0):allTagRule ((fringe K f d).card) ((paired f).card)
      ((pureSigns K f d).card) (actual K f d):=fun few=>allTagDemand K ho pref d no few
  have left:=rule c m;have right:=rule (!c) m'
  rw [size,k,p,a] at left
  rw [size,k,q,bb,actualFlip] at right
  exact List.mem_filter.mpr ⟨frontierShrink K ho pref c k p q a bb pick e,decide_eq_true ⟨left,right⟩⟩

theorem firmCounts:(frontierFinal 9).Nodup ∧ (frontierFinal 10).Nodup ∧
    (frontierFinal 9).length=4 ∧ (frontierFinal 10).length=11 ∧
    frontierFinal 9=frontierAfter 9 ∧
    ((frontierAfter 10).filter (fun d=>decide (d∉frontierFinal 10)))=
      [⟨12,1,2,0⟩,⟨12,2,1,0⟩,⟨11,2,2,0⟩,⟨10,2,3,0⟩]:=by decide +kernel
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.frontierFirm
#print axioms Cached8101.Cross.BlockBudget.firmCounts

