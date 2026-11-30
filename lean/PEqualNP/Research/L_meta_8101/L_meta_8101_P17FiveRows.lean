import PEqualNP.Research.L_meta_8101.L_meta_8101_P11SmallPhysical
namespace Cached8101.Cross.BlockBudget.Five17
def Valid (k u : Nat) (D : Caps) (s : Item) : Prop :=
  s.h≤k ∧ s.v≤u ∧ s.n≤3 ∧ s.t≤s.h ∧ s.g≤s.h ∧ s.b≤s.v ∧
    primary D 5 s.n s.h s.v ∧ clear D 5 5 s.h s.v s.t s.g s.b
instance (k u D s) : Decidable (Valid k u D s):=by unfold Valid; infer_instance
theorem zeroValid (k u D) : Valid k u D zero:=by
  simp [Valid,zero,primary,LinearBudget.fits,clear,en,ce]
def TagFit (bank:Bank) (k j mode:Nat) (D:Caps) (r s l:Item):Prop:=
  k*(k-1)+1≤D.z+r.h*(k-r.h)+s.h*(k-s.h)+l.h*min mode (k-l.h)+
    bank j (k-(r.n+s.n+l.n)) (D.z-(en r.n r.h+en s.n s.h+en l.n l.h)) D.y
def SmallProfile (bank : Bank) (a k j p mode : Nat) (D : Caps) : Prop :=
  ∃r s l : Item,Valid k (a-k) D r ∧ Valid k (a-k) D s ∧ (p≤1 → s=zero) ∧
    Valid k 0 D l ∧ (mode=0 → l=zero) ∧ Fits bank a k j mode D r s l ∧ TagFit bank k j mode D r s l

open SixCore (core taggedInCore)
open ProfileRoute (h v)
open Restricted (omissions)
attribute [local irreducible] core near vertices pureSigns omissions
set_option maxHeartbeats 900000
theorem validSmall (K : Candidate) {f : V→OperandId 20} (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f)
    {c : Bool} (R : ProfileRoute K f c) (F : FreeRoute K f c R)
    (col : ∀q∈core K.A K.B (!c),degree (core K.A K.B c) q≤5)
    (row : ∀q∈core K.A K.B c,degree (core K.A K.B (!c)) q≤5) {mode}
    (limit : ∀s∈mixed K f c,mixLimit mode (h K f c s) (omissions K c s).card) :
    let k:=(paired f).card; let a:=(core K.A K.B c).card; let D:=actual K f c
    (∀s∈pureSigns K f c,Valid k (a-k) D (pureItem R F s)) ∧
    (∀s∈mixed K f c,Valid k 0 D (mixItem R F s) ∧ (mode=0 → mixItem R F s=zero)) ∧
    (∀s∈unpairedCoreSigns K f c,Deposit a k 5 (R.n s) (h K f c s) (omissions K c s).card) := by
  classical
  let A:=core K.A K.B c; let k:=(paired f).card; let D:=actual K f c
  have u : (fringe K f c).card=A.card-k:=by
    unfold fringe; rw [Finset.card_sdiff_of_subset (taggedInCore ho pref c),taggedCount ho]
  obtain ⟨pValid,cValid⟩:=validRows K ho pref R F col row (show Within D D from ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩)
  have small (s) : h K f c s≤k:= (Finset.card_le_card Finset.inter_subset_left).trans (taggedCount ho c).le
  constructor
  · intro s sp; have sf:=pureSubsetFree sp
    have hr:=R.holdBounds ho pref col s; have cl:=FreeRoute.clearBounds K f c s
    exact ⟨small s,(Finset.card_le_card Finset.inter_subset_left).trans u.le,hr.2.1,
      Finset.card_le_card (F.inHeld s),cl.1,cl.2.1,pValid s (Finset.mem_union_left _ sf),cValid s sf⟩
  constructor
  · intro s sm; have sf:=(Finset.mem_sdiff.mp sm).1
    have hr:=R.holdBounds ho pref col s; have cl:=FreeRoute.clearBounds K f c s
    have th:=Finset.card_le_card (F.inHeld s)
    change F.t s≤h K f c s at th
    refine ⟨⟨small s,le_rfl,hr.2.1,th,cl.1,le_rfl,primaryZero (pValid s (Finset.mem_union_left _ sf)),clearZero (cValid s sf)⟩,?_⟩
    intro nil; have hs:=(limit s sm).1 nil
    have nn : R.n s=0:=Nat.eq_zero_of_le_zero (hr.1.trans hs.le)
    have tt : F.t s=0:=Nat.eq_zero_of_le_zero (th.trans hs.le)
    have gg : FreeRoute.g K f c s=0:=Nat.eq_zero_of_le_zero (cl.1.trans hs.le)
    simp [mixItem,zero,nn,tt,gg,hs]
  · intro s sx; obtain ⟨nh,n3,d1,d2⟩:=R.holdBounds ho pref col s
    have om:=omissionBudget K ho pref c s
    exact ⟨n3,nh,small s,fun z => by have q:=d1 z; omega,fun z => by have q:=d2 z; omega,
      by omega,ownerOmitPoint K ho c col sx⟩
end Cached8101.Cross.BlockBudget.Five17
#print axioms Cached8101.Cross.BlockBudget.Five17.validSmall
