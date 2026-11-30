import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Shore
namespace Cached8101.Cross.BlockBudget
open SixCore (core taggedInCore)
open ProfileRoute (h)
attribute [local irreducible] core vertices near pureSigns
set_option maxHeartbeats 900000
theorem shape (K : Candidate) {f : V→OperandId 20} (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f)
    (c) {d r} (cap : ∀q∈core K.A K.B (!c),degree (core K.A K.B c) q≤d)
    (row : ∀q∈core K.A K.B c,degree (core K.A K.B (!c)) q≤r) :
    let D:=actual K f c; let k:=(paired f).card; let A:=core K.A K.B c; let B:=core K.A K.B (!c)
    D.z+D.x+D.y+D.w=edges A B ∧ D.y+D.w≤d*(B.card-k) ∧ D.x+D.w≤r*(A.card-k) := by
  let A:=core K.A K.B c; let B:=core K.A K.B (!c); let T:=tagged f c; let M:=tagged f (!c)
  let U:=fringe K f c; let Vv:=fringe K f (!c)
  let k:=(paired f).card; let z:=edges T M; let x:=edges U M; let y:=edges T Vv; let w:=edges U Vv
  have subT:=taggedInCore ho pref c; have subM:=taggedInCore ho pref (!c)
  have af : w+y=edges A Vv:=splitShore subT Vv
  have bf : w+x=edges B U:=by change edges U Vv+edges U M=edges B U; rw [symmetric U Vv,symmetric U M]; exact splitShore subM U
  have m2 : x+z=edges A M:=splitShore subT M
  have m3 : edges A Vv+edges A M=edges A B:=Finset.sum_sdiff (f:=degree A) subM
  have cnt (s) : (fringe K f s).card=(core K.A K.B s).card-k:=by
    unfold fringe; rw [Finset.card_sdiff_of_subset (taggedInCore ho pref s),taggedCount ho]
  have va:=Finset.sum_le_sum (s:=Vv) (fun q qm => cap q (Finset.mem_sdiff.mp qm).1)
  have vb:=Finset.sum_le_sum (s:=U) (fun q qm => row q (Finset.mem_sdiff.mp qm).1)
  change edges A Vv≤∑_∈Vv,d at va; change edges B U≤∑_∈U,r at vb
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm Vv.card,cnt (!c)] at va
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm U.card,cnt c] at vb
  change edges A Vv≤d*(B.card-k) at va
  change edges B U≤r*(A.card-k) at vb
  change z+x+y+w=edges A B ∧ y+w≤d*(B.card-k) ∧ x+w≤r*(A.card-k)
  omega
structure Cert where
  box : Caps
  left : Weights
  right : Weights
  total : Nat
def Checked (B : Cert) (k a b d r : Nat) : Prop :=
  Rules B.left k a d r B.box ∧ Rules B.right k b r d B.box.flip ∧
    B.left.solo≤B.total ∧ B.right.solo≤B.total ∧ B.left.both+B.right.both≤B.total
def Cuts (B : Cert) (k a b p q m : Nat) (D : Caps) : Prop :=
  Within D B.box ∧ pay B.left D p (b-k)+pay B.right D.flip q (a-k)+m*B.total <
    need B.left k a (a-k)+need B.right k b (b-k)
instance (D C) : Decidable (Within D C):=by unfold Within; infer_instance
instance (B k a b p q m D) : Decidable (Cuts B k a b p q m D):=by unfold Cuts; infer_instance

theorem sound (K : Candidate) {f : V→OperandId 20} (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (c) (C : Cert) {d r}
    (cap : ∀q∈core K.A K.B (!c),degree (core K.A K.B c) q≤d)
    (row : ∀q∈core K.A K.B c,degree (core K.A K.B (!c)) q≤r)
    (chk : Checked C (paired f).card (core K.A K.B c).card (core K.A K.B (!c)).card d r) :
    ¬Cuts C (paired f).card (core K.A K.B c).card (core K.A K.B (!c)).card
      (pureSigns K f c).card (pureSigns K f (!c)).card (mixed K f c).card (actual K f c) := by
  classical
  rintro ⟨box,neg⟩
  obtain ⟨ch,cv,sl,sr,j⟩:=chk
  have wb : Within (actual K f (!c)) C.box.flip:=by
    rw [actualFlip]; exact ⟨box.1,box.2.2.1,box.2.1,box.2.2.2⟩
  have left:=shore K ho pref tight c C.left cap row box ch
  have right:=shore K ho pref tight (!c) C.right (by simpa only [Bool.not_not] using row)
    (by simpa only [Bool.not_not] using cap) wb cv
  simp only [Bool.not_not] at right
  rw [actualFlip,mixed_swap] at right
  have cnt (s) : (fringe K f s).card=(core K.A K.B s).card-(paired f).card:=by
    unfold fringe; rw [Finset.card_sdiff_of_subset (taggedInCore ho pref s),taggedCount ho]
  rw [cnt,cnt] at left right
  have perm (i) (_ : i∈mixed K f c) :
      bonus C.left (h K f c i) (h K f (!c) i)+bonus C.right (h K f (!c) i) (h K f c i)≤C.total:=by
    unfold bonus LinearBudget.bonus; split_ifs <;> omega
  have cut:=Finset.sum_le_sum perm; rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at cut
  omega
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.sound
