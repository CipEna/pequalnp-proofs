import PEqualNP.Research.L_meta_8101.L_meta_8101_P19PhysicalState
import PEqualNP.Research.L_meta_8101.L_meta_8101_P19FringeCenters
namespace Cached8101.Cross.BlockBudget.Owner19
open SixCore (core)
open Six18 (dep)
attribute [local irreducible] core near vertices pureSigns actual Five17.Valid Fits Five17.TagFit
set_option maxHeartbeats 1700000

def centerPay (k:Nat) (r:Item):Nat:=Center19.cap k r.v r.t r.g
structure Linked (K:Candidate) (bank:Bank) (D:Caps) (r s:Item) (E:Extras) (f:V→OperandId 20) (c:Bool):Prop extends State bank D r s E f c where
  demand:6-(r.n+s.n)≤(Center19.holders K f c).card
  supply:(Center19.holders K f (!c)).card≤centerPay 6 r+centerPay 6 s

theorem links {K f c D bank km Z Omax} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (p:(pureSigns K f c).card=2) (q:(pureSigns K f (!c)).card=2) (eq:actual K f c=D)
    (bk:BankOK bank 9 km 5 3 Z Omax) (km6:6≤km) (z:D.z≤Z) (om:D.y+D.w≤Omax):
    ∃r s E,Linked K bank D r s E f c:=by
  classical
  have cnt:=partsCount K ho c;have nil:mixed K f c=∅:=Finset.card_eq_zero.mp (by omega)
  obtain ⟨i,j,ij,pair⟩:=Finset.card_eq_two.mp p
  obtain ⟨R⟩:=getProfile K ho pref c;obtain ⟨F,agr⟩:=Aligned19.chooseAligned ho pref R
  have bank':BankOK bank (core K.A K.B c).card km 5 3 Z Omax:=a ▸ bk
  have bare:=Five17.namedBareShore K ho pref c bank' (fun q _=>maxDegree _ q) (fun q _=>maxDegree _ q)
    (emptyMode K (Finset.card_eq_zero.mpr nil)) (k ▸ km6) (by rw [b,k] <;> decide) (eq ▸ z) (eq ▸ om) ij pair nil R F
  dsimp only at bare;rw [a,b,k,eq] at bare
  have aligned:=actualAlign ho pref agr k a ij pair nil
  obtain ⟨E,ul,vl,wl,fit,lo⟩:=actualExtra ho pref R F k a b ij pair nil
  have lower:=actualOwn ho pref F ij pair lo
  have upper:=actualIncoming ho pref F ij ((Fringe18.bareEq nil).trans pair) k
  rw [eq] at aligned fit upper
  have mass:=R.toPacking.groupSum
  rw [sumParts K f c,pair,nil,Finset.sum_pair ij,Finset.sum_empty,Nat.add_zero,taggedCount ho,k] at mass
  have dem:=Center19.primaryDemand R
  have supply:=Center19.holderCapacity F ho pref
  rw [Fringe18.bareEq nil,pair,Finset.sum_pair ij,k] at supply
  refine ⟨_,_,E,⟨bare.1,bare.2.1,bare.2.2.1,bare.2.2.2,aligned,ul,vl,wl,fit,lower,upper⟩,?_,supply⟩
  change 6-(R.n i+R.n j)≤_
  change R.n i+R.n j+∑s∈unpairedCoreSigns K f c,R.n s=6 at mass;omega
end Cached8101.Cross.BlockBudget.Owner19
#print axioms Cached8101.Cross.BlockBudget.Owner19.links
