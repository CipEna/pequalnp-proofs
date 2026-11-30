import PEqualNP.Research.L_meta_8101.L_meta_8101_P16BarePhysical
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11BankA9
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16TagPair
namespace Cached8101.Cross.BlockBudget.Triple16
open SixCore (core taggedInCore)
open ProfileRoute (h)
attribute [local irreducible] vertices near core pureSigns Restricted.omissions
set_option maxHeartbeats 1200000
abbrev D:Caps:=⟨6,5,3,1⟩
def total (g:Item→Nat) (r s l:Item):=g r+g s+g l
abbrev N:=Item.n
abbrev E (r:Item):=en r.n r.h
abbrev M (r:Item):=r.h*(7-r.h)
def feasible (r s l:Item):Prop:=
  Three.Valid 7 4 D r ∧ Three.Valid 7 4 D s ∧ Three.Valid 7 4 D l ∧
  total N r s l≤7 ∧ total E r s l≤6 ∧ total (fun i=>i.n*i.v) r s l≤5 ∧
  7≤total Item.h r s l ∧ 4≤total Item.v r s l ∧
  43≤6+total M r s l+BankA9.bound 2 (7-total N r s l) (6-total E r s l) 3 ∧
  total Item.t r s l=7 ∧ 4≤total Item.g r s l ∧ 3≤total Item.b r s l ∧
  total (fun i=>ce i.t i.g) r s l≤6 ∧ total (fun i=>i.t*i.b) r s l≤5
theorem actualTriple {K f S c} (C:State K f S c 7 11 9 3 2 0 D)
    (col:∀y∈core K.A K.B (!c),degree (core K.A K.B c) y≤3)
    (row:∀x∈core K.A K.B c,degree (core K.A K.B (!c)) x≤3):∃r s l,feasible r s l:=by
  classical
  obtain ⟨R⟩:=getProfile K C.owns C.prefers c;obtain ⟨F⟩:=blockedFreeRoute K C.owns C.prefers R
  obtain ⟨i,j,u,ij,iu,ju,triple⟩:=Finset.card_eq_three.mp C.pure
  let P:=pureSigns K f c;let X:=unpairedCoreSigns K f c;let H:=h K f c;let O:=tagMarkers K f c
  let r:=pureItem R F i;let s:=pureItem R F j;let l:=pureItem R F u
  have nil:mixed K f c=∅:=Finset.card_eq_zero.mp C.mixedSize
  have free:freeFor K f c=P:=by
    apply Finset.Subset.antisymm _ pureSubsetFree
    intro v vm;by_contra no
    have bad:v∈mixed K f c:=Finset.mem_sdiff.mpr ⟨vm,no⟩
    rw [nil] at bad;exact Finset.notMem_empty v bad
  have sumP (g:OperandId 20→Nat):(∑x∈P,g x)=g i+g j+g u:=by
    simp [P,triple,ij,iu,ju,Nat.add_assoc]
  have parts (g:OperandId 20→Nat):(∑x∈labelsAll K f c,g x)=(g i+g j+g u)+(∑x∈X,g x):=by
    rw [sumParts,nil,Finset.sum_empty,Nat.add_zero,sumP]
  obtain ⟨vp,_,vx⟩:=Three.validSmall K C.owns C.prefers R F col row (emptyMode K C.mixedSize)
  rw [C.shared,C.leftSize,C.allocation] at vp
  have count:=R.toPacking.groupSum
  change (∑x∈labelsAll K f c,R.n x)=(tagged f c).card at count
  rw [parts,taggedCount C.owns,C.shared] at count
  have enb:=R.totalCharges.1
  change (∑x∈labelsAll K f c,en (R.n x) (H x))≤(actual K f c).z at enb
  rw [parts,C.allocation] at enb
  have dis (x):H x+O x≤7:=by rw [←C.shared];exact disjointMarkers C.owns
  have size:X.card≤2:=by
    apply Finset.card_image_le.trans
    change (core K.A K.B (!c) \ tagged f (!c)).card≤2
    rw [Finset.card_sdiff_of_subset (taggedInCore C.owns C.prefers (!c)),taggedCount C.owns,C.shared,C.rightSize]
  have budget:=markerSum K C.owns c;rw [C.allocation] at budget
  have cap:=bankSound X R.n H O BankA9.checked (fun x xm=>by
    obtain ⟨n3,nh,hk,dc,th,_,od⟩:=vx x xm
    have dd:=dis x
    exact ⟨n3,nh,hk.trans_eq C.shared,fun hn=>(dc hn).trans (by decide),th,by omega,
      ((Finset.card_le_card (Finset.inter_subset_right : tagOmit K f c x ⊆ Restricted.omissions K c x)).trans od).trans (by decide)⟩)
    size (by decide) (by omega)
    (e:=6-(en (R.n i) (H i)+en (R.n j) (H j)+en (R.n u) (H u)))
    (by change _≤6 at enb;omega) ((Nat.sub_le ..).trans (by decide)) budget (by decide)
  rw [show (∑x∈X,R.n x)=7-(R.n i+R.n j+R.n u) by omega] at cap
  have dem:=(R.splitDemand C.owns C.prefers).1
  change (paired f).card*((paired f).card-1)≤(actual K f c).z+∑x∈labelsAll K f c,H x*O x at dem
  rw [C.shared,C.allocation,parts] at dem
  have per (x):H x*O x≤H x*(7-H x):=Nat.mul_le_mul_left _ (by have :=dis x;omega)
  have dm:43≤6+total M r s l+BankA9.bound 2 (7-total N r s l) (6-total E r s l) 3:=by
    change 42≤6+(H i*O i+H j*O j+H u*O u+_) at dem
    change 43≤6+(H i*(7-H i)+H j*(7-H j)+H u*(7-H u))+BankA9.bound 2 (7-(R.n i+R.n j+R.n u)) (6-(en (R.n i) (H i)+en (R.n j) (H j)+en (R.n u) (H u))) 3
    have :=per i;have :=per j;have :=per u;change _≤BankA9.bound 2 _ _ 3 at cap;omega
  have cost (w:OperandId 20→Nat) (hh:(∑x∈P,w x)≤(actual K f c).x):w i+w j+w u≤5:=by rwa [sumP,C.allocation] at hh
  have pc:=cost (fun x=>R.n x*ProfileRoute.v K f c x) ((Finset.sum_le_sum_of_subset (pureSubsetFree.trans Finset.subset_union_left)).trans R.totalCharges.2)
  have bc:=cost (fun x=>F.t x*FreeRoute.b K f c x) ((Finset.sum_le_sum_of_subset pureSubsetFree).trans (F.totals C.owns C.prefers).2)
  have bz:=(F.totals C.owns C.prefers).1
  rw [free,sumP] at bz;change _≤(actual K f c).z at bz;rw [C.allocation] at bz
  have bt:=F.count C.owns;rw [free,sumP,C.shared] at bt
  have tc:=(taggedCount C.owns c).trans C.shared
  have fc:(fringe K f c).card=4:=by unfold fringe;rw [Finset.card_sdiff_of_subset (taggedInCore C.owns C.prefers c),tc,C.leftSize]
  obtain ⟨ph,pv⟩:=pureNeeds K C.owns C.prefers c
  rw [tc,sumP] at ph;rw [fc,sumP] at pv
  obtain ⟨g,b⟩:=FreeRoute.pureCover K C.owns C.prefers c
  change (paired f).card≤_+(actual K f c).y at g;change (fringe K f c).card≤_+(actual K f c).w at b
  rw [C.shared,sumP,C.allocation] at g;rw [fc,sumP,C.allocation] at b
  refine ⟨r,s,l,vp i (by simp [triple]),vp j (by simp [triple]),vp u (by simp [triple]),?_,?_,pc,ph,pv,dm,bt,?_,?_,bz,bc⟩
  · change R.n i+R.n j+R.n u≤7;omega
  · change en (R.n i) (H i)+en (R.n j) (H j)+en (R.n u) (H u)≤6;change _≤6 at enb;omega
  · change 4≤FreeRoute.g K f c i+FreeRoute.g K f c j+FreeRoute.g K f c u;change 7≤_+3 at g;omega
  · change 3≤FreeRoute.b K f c i+FreeRoute.b K f c j+FreeRoute.b K f c u;change 4≤_+1 at b;omega
end Cached8101.Cross.BlockBudget.Triple16
#print axioms Cached8101.Cross.BlockBudget.Triple16.actualTriple
