import PEqualNP.Research.L_meta_8101.L_meta_8101_P18DepthCriterion
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18ThreeExtra
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18FourBank
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18FourRows
namespace Cached8101.Cross.BlockBudget.Six18
open SixCore (core)
open Fringe18 (fringePay fringeCount bareEq)
attribute [local irreducible] near core vertices pureSigns actual paired FourBank18.bound Five17.Valid Fits Five17.TagFit
set_option maxHeartbeats 4000000
abbrev fourContact:Caps:=Four18.Four.D
def namedPay (r:Item):Nat:=fringePay r.t r.g r.v
def fourRule (r s:Item):Prop:=
  3≤namedPay r+namedPay s → trialOK fourContact r s ∧ 2 ≤ inTwo fourContact r s+inThree r s
instance (r s):Decidable (fourRule r s):=by unfold fourRule;infer_instance
theorem allFour:∀p∈Four18.Four.T,fourRule p.1 p.2:=by decide +kernel

theorem physicalFour {K f c i j} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (ij:i≠j) (pair:pureSigns K f c={i,j}) (nil:mixed K f c=∅)
    (R:ProfileRoute K f c) (F:FreeRoute K f c R) (alloc:actual K f c=fourContact):
    let r:=pureItem R F i;let s:=pureItem R F j;let D:=actual K f c
    trialOK D r s ∧ 2 ≤ inTwo D r s+inThree r s:=by
  have bank:BankOK FourBank18.bound (core K.A K.B c).card 6 5 3 6 7:=by rw [a];exact FourBank18.checked
  have data:=Five17.namedBareShore K ho pref c bank (fun q _=>maxDegree _ q) (fun q _=>maxDegree _ q)
    (emptyMode K (Finset.card_eq_zero.mpr nil)) k.le (by rw [b,k] <;> decide)
    (by rw [alloc] <;> decide) (by rw [alloc] <;> decide) ij pair nil R F
  dsimp only at data;rw [a,b,k,alloc] at data
  have fr:=Fringe18.fringeDemand F ho pref
  rw [fringeCount ho pref,a,k,bareEq nil,pair,Finset.sum_pair ij] at fr
  rw [alloc]
  exact allFour _ (Four18.Four.checked data.1 data.2.1 data.2.2.1 data.2.2.2) fr

theorem fourClosed {K f c} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (lc:(pureSigns K f c).card=2) (rc:(pureSigns K f (!c)).card=2):actual K f c≠fourContact:=by
  intro eq
  have cnt:=partsCount K ho c
  have nil:mixed K f c=∅:=Finset.card_eq_zero.mp (by omega)
  have nil':mixed K f (!c)=∅:=by rwa [mixed_swap]
  have aa:(core K.A K.B (!(!c))).card=9:=by rwa [Bool.not_not]
  have opp:actual K f (!c)=fourContact:=by rw [actualFlip,eq];rfl
  obtain ⟨i,j,ij,pair⟩:=Finset.card_eq_two.mp lc
  obtain ⟨x,y,xy,pair'⟩:=Finset.card_eq_two.mp rc
  obtain ⟨R⟩:=getProfile K ho pref c;obtain ⟨F⟩:=blockedFreeRoute K ho pref R
  obtain ⟨Q⟩:=getProfile K ho pref (!c);obtain ⟨G⟩:=blockedFreeRoute K ho pref Q
  have pos:=fivePositiveFromTrial ho pref k b aa xy pair' nil' Q G (physicalFour ho pref k b aa xy pair' nil' Q G opp).1
  have lo:=(physicalFour ho pref k a b ij pair nil R F eq).2
  have hi:=transfer ho pref k ij pair R F pos
  have z:(actual K f c).z=6:=congrArg Caps.z eq
  dsimp only at lo hi
  omega
end Cached8101.Cross.BlockBudget.Six18
#print axioms Cached8101.Cross.BlockBudget.Six18.fourClosed
