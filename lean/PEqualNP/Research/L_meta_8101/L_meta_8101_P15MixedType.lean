import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Pair
namespace Cached8101.Cross.BlockBudget
open SixCore (core taggedInCore)
open ProfileRoute (h)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 900000

/-- An unoccupied label may be assigned to the left-only class.
Its actual bonus in both shore estimates is zero. -/
def leftTag (_x y:Nat):Nat:=if y=0 then 1 else 0
def rightTag (x y:Nat):Nat:=if y=0 then 0 else if x=0 then 1 else 0
def pairTag (x y:Nat):Nat:=if y=0 then 0 else if x=0 then 0 else 1
structure TypeCount where
  l:Nat
  r:Nat
  b:Nat
deriving DecidableEq, Repr
noncomputable def countTypes (K:Candidate) (f:V→OperandId 20) (c:Bool):TypeCount:=
  let M:=mixed K f c
  let x:=h K f c;let y:=h K f (!c)
  ⟨∑s∈M,leftTag (x s) (y s),∑s∈M,rightTag (x s) (y s),∑s∈M,pairTag (x s) (y s)⟩

theorem typeTotal (K:Candidate) (f:V→OperandId 20) (c:Bool):
    let t:=countTypes K f c;t.l+t.r+t.b=(mixed K f c).card:=by
  unfold countTypes;dsimp only
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  have all (x y):leftTag x y+rightTag x y+pairTag x y=1:=by
    by_cases a:y=0 <;> by_cases b:x=0 <;> simp [leftTag,rightTag,pairTag,a,b]
  simp only [all,Finset.sum_const,smul_eq_mul,Nat.mul_one]

def TypeCut (C:Cert) (t:TypeCount) (k a b p q:Nat) (D:Caps):Prop:=
  Within D C.box ∧ pay C.left D p (b-k)+pay C.right D.flip q (a-k)+
    C.left.solo*t.l+C.right.solo*t.r+(C.left.both+C.right.both)*t.b <
    need C.left k a (a-k)+need C.right k b (b-k)
instance (C t k a b p q D):Decidable (TypeCut C t k a b p q D):=by unfold TypeCut;infer_instance
def TypeValid (C:Cert) (k a b d r:Nat):Prop:=
  Rules C.left k a d r C.box ∧ Rules C.right k b r d C.box.flip

theorem typeSound (K:Candidate) {f} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    {S} (tight:Matching.TightSet K (paired f).card S) (c:Bool) (C:Cert) {d r}
    (col:∀v∈core K.A K.B (!c),degree (core K.A K.B c) v≤d)
    (row:∀v∈core K.A K.B c,degree (core K.A K.B (!c)) v≤r)
    (ok:TypeValid C (paired f).card (core K.A K.B c).card (core K.A K.B (!c)).card d r):
    ¬TypeCut C (countTypes K f c) (paired f).card (core K.A K.B c).card (core K.A K.B (!c)).card
      (pureSigns K f c).card (pureSigns K f (!c)).card (actual K f c):=by
  rintro ⟨box,cut⟩
  have wb:Within (actual K f (!c)) C.box.flip:=by rw [actualFlip];exact ⟨box.1,box.2.2.1,box.2.1,box.2.2.2⟩
  have left:=shore K ho pref tight c C.left col row box ok.1
  have right:=shore K ho pref tight (!c) C.right (by simpa only [Bool.not_not] using row)
    (by simpa only [Bool.not_not] using col) wb ok.2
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
#print axioms Cached8101.Cross.BlockBudget.typeSound
