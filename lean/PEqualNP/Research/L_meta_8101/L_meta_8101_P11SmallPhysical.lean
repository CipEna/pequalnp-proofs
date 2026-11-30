import PEqualNP.Research.L_meta_8101.L_meta_8101_P11SmallRows
namespace Cached8101.Cross.BlockBudget
open SixCore (core taggedInCore)
open ProfileRoute (h v)
open Restricted (omissions)
attribute [local irreducible] near core vertices pureSigns omissions
set_option maxHeartbeats 1000000
noncomputable def pureItem {K f c} (R : ProfileRoute K f c) (F : FreeRoute K f c R) (s : OperandId 20) : Item :=
  ⟨R.n s,h K f c s,v K f c s,F.t s,FreeRoute.g K f c s,FreeRoute.b K f c s⟩
noncomputable def mixItem {K f c} (R : ProfileRoute K f c) (F : FreeRoute K f c R) (s : OperandId 20) : Item :=
  ⟨R.n s,h K f c s,0,F.t s,FreeRoute.g K f c s,0⟩
theorem validSmall (K : Candidate) {f : V→OperandId 20} (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f)
    {c : Bool} (R : ProfileRoute K f c) (F : FreeRoute K f c R)
    (col : ∀q∈core K.A K.B (!c),degree (core K.A K.B c) q≤4)
    (row : ∀q∈core K.A K.B c,degree (core K.A K.B (!c)) q≤4) {mode}
    (limit : ∀s∈mixed K f c,mixLimit mode (h K f c s) (omissions K c s).card) :
    let k:=(paired f).card; let a:=(core K.A K.B c).card; let D:=actual K f c
    (∀s∈pureSigns K f c,Valid k (a-k) D (pureItem R F s)) ∧
    (∀s∈mixed K f c,Valid k 0 D (mixItem R F s) ∧ (mode=0 → mixItem R F s=zero)) ∧
    (∀s∈unpairedCoreSigns K f c,Deposit a k 4 (R.n s) (h K f c s) (omissions K c s).card) := by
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
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.validSmall
