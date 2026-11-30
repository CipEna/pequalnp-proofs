import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Mode
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10GuardedSeven
namespace Cached8101.Cross.BlockBudget
open SixCore (core taggedInCore)
open ProfileRoute (h)
open Restricted (omissions)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 700000
def CheckedFor (kind : LinearBudget.Kind) (B : Cert) (k a b d r : Nat) : Prop :=
  Rules B.left k a d r B.box ∧ Rules B.right k b r d B.box.flip ∧
    LinearBudget.bonusOK kind B.left.toWeights B.right.toWeights B.total
def Seen (K : Candidate) (f : V→OperandId 20) (c : Bool) (kind : LinearBudget.Kind) : Prop :=
  ∀i∈mixed K f c,LinearBudget.present kind (h K f c i) (h K f (!c) i)
theorem hasKind (K : Candidate) {f : V→OperandId 20} {c} (one : (mixed K f c).card=1) :
    ∃kind,Seen K f c kind:=by
  obtain ⟨s,ss⟩:=Finset.card_eq_one.mp one
  let kind : LinearBudget.Kind:=if h K f (!c) s=0 then .left else if h K f c s=0 then .right else .both
  refine ⟨kind,?_⟩
  intro i im; obtain rfl:=Finset.mem_singleton.mp (ss ▸ im)
  unfold kind; split_ifs <;> simp only [LinearBudget.present] <;> omega
def modes (kind : LinearBudget.Kind) : Nat×Nat:=match kind with
  | .left => (5,0) | .right => (0,5) | .both => (1,1)
theorem allowedKind (K : Candidate) {f : V→OperandId 20} (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) {c kind} (seen : Seen K f c kind) :
    Allowed K f c (modes kind).1 ∧ Allowed K f (!c) (modes kind).2 := by
  have five (d) : Allowed K f d 5:=by intro i im; exact ⟨by omega,fun _ => mixedFive K im⟩
  cases kind with
  | left =>
    refine ⟨five _,?_⟩; intro i im
    have nil:=seen i (by rwa [mixed_swap] at im)
    change h K f (!c) i=0 at nil
    exact ⟨fun _ => nil,by omega⟩
  | right =>
    refine ⟨?_,five _⟩; intro i im
    have nil:=seen i im; change h K f c i=0 at nil
    exact ⟨fun _ => nil,by omega⟩
  | both =>
    constructor
    · intro i im; exact ⟨by simp [modes],fun _ => mixedOtherCap K ho pref tight im (seen i im).2⟩
    · intro i im; have orig : i∈mixed K f c:=by rwa [mixed_swap] at im
      exact ⟨by simp [modes],fun _ => mixedOtherCap K ho pref tight im (by simpa only [Bool.not_not] using (seen i orig).1)⟩
theorem soundFor (K : Candidate) {f : V→OperandId 20} (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (c) (C : Cert) (kind : LinearBudget.Kind) {d r}
    (cap : ∀q∈core K.A K.B (!c),degree (core K.A K.B c) q≤d)
    (row : ∀q∈core K.A K.B c,degree (core K.A K.B (!c)) q≤r)
    (seen : ∀i∈mixed K f c,LinearBudget.present kind (h K f c i) (h K f (!c) i))
    (chk : CheckedFor kind C (paired f).card (core K.A K.B c).card (core K.A K.B (!c)).card d r) :
    ¬Cuts C (paired f).card (core K.A K.B c).card (core K.A K.B (!c)).card
      (pureSigns K f c).card (pureSigns K f (!c)).card (mixed K f c).card (actual K f c) := by
  classical
  rintro ⟨box,neg⟩
  obtain ⟨ch,cv,ok⟩:=chk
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
  have perm (i) (im : i∈mixed K f c) :
      bonus C.left (h K f c i) (h K f (!c) i)+bonus C.right (h K f (!c) i) (h K f c i)≤C.total:=by
    exact LinearBudget.bonusFor ok (seen i im)
  have cut:=Finset.sum_le_sum perm; rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at cut
  omega
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.soundFor
