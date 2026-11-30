import PEqualNP.Research.L_meta_8101.L_meta_8101_P15OwnerSaturation
namespace Cached8101.Cross.BlockBudget
open SixCore (core taggedInCore)
open ProfileRoute (h)
attribute [local irreducible] core near vertices pureSigns Restricted.omissions
set_option maxHeartbeats 1500000
def tagFits (bank:Bank) (k j:Nat) (D:Caps) (x h y i:Nat):Prop:=
  k*(k-1)+1≤D.z+h*(k-h)+i*(k-i)+bank j (k-(x+y)) (D.z-(en x h+en y i)) D.y
instance (bank k j D x h y i):Decidable (tagFits bank k j D x h y i):=by unfold tagFits;infer_instance
theorem taggedPair {K f S c k a b p q D} (C:State K f S c k a b p q 0 D)
    (R:ProfileRoute K f c) (F:FreeRoute K f c R) {i j} (ne:i≠j) (pair:pureSigns K f c={i,j})
    {bank J Z Y} (ok:BankOK bank k k 4 J Z Y) (bounds:b-k≤J ∧ D.z≤Z ∧ D.y≤Y):
    tagFits bank k (b-k) D (R.n i) (h K f c i) (R.n j) (h K f c j):=by
  classical
  let X:=unpairedCoreSigns K f c;let O:=tagMarkers K f c;let H:=h K f c
  have nil:mixed K f c=∅:=Finset.card_eq_zero.mp C.mixedSize
  have parts (g:OperandId 20→Nat):(∑s∈labelsAll K f c,g s)=g i+g j+(∑s∈X,g s):=by
    rw [sumParts,pair,Finset.sum_pair ne,nil,Finset.sum_empty,Nat.add_zero]
  have size:X.card≤b-k:=by
    apply (Finset.card_image_le).trans
    change (core K.A K.B (!c) \ tagged f (!c)).card≤b-k
    rw [Finset.card_sdiff_of_subset (taggedInCore C.owns C.prefers (!c)),taggedCount C.owns,C.shared,C.rightSize]
  have count:=R.toPacking.groupSum
  change (∑s∈labelsAll K f c,R.n s)=(tagged f c).card at count
  rw [parts,taggedCount C.owns,C.shared] at count
  have cost:=R.totalCharges.1
  change (∑s∈labelsAll K f c,en (R.n s) (H s))≤(actual K f c).z at cost
  rw [parts,C.allocation] at cost
  have vx:=(validSmall K C.owns C.prefers R F C.col C.row (emptyMode K C.mixedSize)).2.2
  have dis (s):H s+O s≤k:=by rw [←C.shared];exact disjointMarkers C.owns
  have debt:=markerSum K C.owns c
  rw [C.allocation] at debt
  have cap:=bankSound X R.n H O ok (fun s sm=>by
    obtain ⟨n3,nh,hk,dc,three,_,od⟩:=vx s sm
    exact ⟨n3,nh,hk.trans_eq C.shared,dc,three,dis s,
        (Finset.card_le_card (Finset.inter_subset_right : tagOmit K f c s ⊆ Restricted.omissions K c s)).trans od⟩)
    size bounds.1 (by omega) (e:=D.z-(en (R.n i) (H i)+en (R.n j) (H j))) (by omega)
    ((Nat.sub_le ..).trans bounds.2.1) debt bounds.2.2
  rw [show (∑s∈X,R.n s)=k-(R.n i+R.n j) by omega] at cap
  have dm:=(R.splitDemand C.owns C.prefers).1
  change (paired f).card*((paired f).card-1)≤(actual K f c).z+∑s∈labelsAll K f c,H s*O s at dm
  rw [C.shared,C.allocation,parts] at dm
  have per (s):H s*O s≤H s*(k-H s):=Nat.mul_le_mul_left _ (by have :=dis s;omega)
  change k*(k-1)+1≤D.z+H i*(k-H i)+H j*(k-H j)+bank (b-k) (k-(R.n i+R.n j)) (D.z-(en (R.n i) (H i)+en (R.n j) (H j))) D.y
  have u:=per i;have v:=per j;omega
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.taggedPair
