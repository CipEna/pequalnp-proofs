import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TagShore
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MixedType
namespace Cached8101.Cross.BlockBudget
open SixCore (core taggedInCore)
open ProfileRoute (h)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 900000

def MarkerCut (C:Cert) (t:TypeCount) (k a b p q:Nat) (D:Caps):Prop:=
  Within D C.box ∧ tagPay C.left D p (b-k)+tagPay C.right D.flip q (a-k)+
    C.left.solo*t.l+C.right.solo*t.r+(C.left.both+C.right.both)*t.b <
    tagNeed C.left k a (a-k)+tagNeed C.right k b (b-k)
instance (C t k a b p q D):Decidable (MarkerCut C t k a b p q D):=by unfold MarkerCut;infer_instance
def MarkerValid (C:Cert) (k a b p q d r:Nat):Prop:=
  TagRules C.left k a p d r C.box ∧ TagRules C.right k b q r d C.box.flip

theorem markerSound (K:Candidate) {f} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    {S} (tight:Matching.TightSet K (paired f).card S) (c:Bool) (C:Cert) {d r}
    (col:∀v∈core K.A K.B (!c),degree (core K.A K.B c) v≤d)
    (row:∀v∈core K.A K.B c,degree (core K.A K.B (!c)) v≤r)
    (ok:MarkerValid C (paired f).card (core K.A K.B c).card (core K.A K.B (!c)).card (pureSigns K f c).card (pureSigns K f (!c)).card d r):
    ¬MarkerCut C (countTypes K f c) (paired f).card (core K.A K.B c).card (core K.A K.B (!c)).card
      (pureSigns K f c).card (pureSigns K f (!c)).card (actual K f c):=by
  rintro ⟨box,cut⟩
  have wb:Within (actual K f (!c)) C.box.flip:=by rw [actualFlip];exact ⟨box.1,box.2.2.1,box.2.1,box.2.2.2⟩
  have left:=tagShore K ho pref tight c C.left col row box ok.1
  have right:=tagShore K ho pref tight (!c) C.right (by simpa only [Bool.not_not] using row)
    (by simpa only [Bool.not_not] using col) wb (by simpa only [Bool.not_not] using ok.2)
  simp only [Bool.not_not] at right;rw [actualFlip,mixed_swap] at right
  have cnt (s):(fringe K f s).card=(core K.A K.B s).card-(paired f).card:=by
    unfold fringe;rw [Finset.card_sdiff_of_subset (taggedInCore ho pref s),taggedCount ho]
  rw [cnt,cnt] at left right
  have per (x y):bonus C.left x y+bonus C.right y x≤C.left.solo*leftTag x y+C.right.solo*rightTag x y+
      (C.left.both+C.right.both)*pairTag x y:=by
    by_cases zero:x=0 <;> by_cases nil:y=0 <;> simp [bonus,LinearBudget.bonus,leftTag,rightTag,pairTag,zero,nil]
  have cost:=Finset.sum_le_sum (s:=mixed K f c) (fun s _=>per (h K f c s) (h K f (!c) s))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at cost
  unfold countTypes at cut;dsimp only at cut
  omega
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.markerSound
