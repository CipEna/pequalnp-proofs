import PEqualNP.Research.L_meta_8101.L_meta_8101_P19Compatibility
namespace Cached8101.Cross.BlockBudget.Owner19
open SixCore (core coreMem taggedInCore)
open ProfileRoute (h v)
open Restricted (omissions)
open Six18 (dep hi)
open Prices19 (premium)
attribute [local irreducible] core near vertices pureSigns omissions
set_option maxHeartbeats 2000000

noncomputable def entry {K f c} (R:ProfileRoute K f c) (s:OperandId 20):Owner:=⟨R.n s,h K f c s⟩
noncomputable def named {K f c} (R:ProfileRoute K f c) (x y z:OperandId 20):Extras:=⟨entry R x,entry R y,entry R z⟩
theorem namedExtra {K f c i j x y z} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (R:ProfileRoute K f c) (F:FreeRoute K f c R) (k:(paired f).card=6)
    (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (ij:i≠j) (pair:pureSigns K f c={i,j}) (nil:mixed K f c=∅) (xy:x≠y) (xz:x≠z) (yz:y≠z) (three:unpairedCoreSigns K f c={x,y,z}):
    let r:=pureItem R F i; let s:=pureItem R F j; let D:=actual K f c
    let E:=named R x y z;legal E.u ∧ legal E.v ∧ legal E.w ∧ ownerFit D r s E ∧
      ∀d,primary r s E d≤dep f c d:=by
  classical
  let X:=unpairedCoreSigns K f c;let H:=h K f c;let Vv:=v K f c
  let O:=fun s=>(omissions K c s).card;let T:=tagMarkers K f c
  let A:=core K.A K.B c;let U:=fringe K f c;let D:=actual K f c
  have uc:U.card=3:=by change (fringe K f c).card=3;rw [Fringe18.fringeCount ho pref,a,k]
  change X={x,y,z} at three
  let o:=fun s=>(⟨R.n s,H s⟩:Owner)
  let E:Extras:=⟨o x,o y,o z⟩
  have valid (q):legal (o q):=by
    obtain ⟨nh,n3,_,two⟩:=R.holdBounds ho pref (fun p _=>maxDegree _ p) q
    have h6:H q≤6:=(Finset.card_le_card (Finset.inter_subset_left : tagHeld K f c q⊆tagged f c)).trans ((taggedCount ho c).trans k).le
    exact ⟨n3,nh,h6,fun n2=>(Nat.le_add_right _ _).trans (two n2)⟩
  have sumX (g:OperandId 20→Nat):(∑s∈X,g s)=g x+g y+g z:=by simp [three,Finset.sum_insert,xy,xz,yz,Nat.add_assoc]
  have sumAll (g:OperandId 20→Nat):(∑s∈labelsAll K f c,g s)=g i+g j+∑s∈X,g s:=by
    rw [sumParts K f c,pair,nil,Finset.sum_pair ij,Finset.sum_empty,Nat.add_zero]
  refine ⟨valid x,valid y,valid z,⟨?_,?_,?_⟩,?_⟩
  · have tot:=R.toPacking.groupSum;rw [sumAll,sumX,taggedCount ho,k] at tot;exact tot
  · have tot:=R.totalCharges.1;rw [sumAll,sumX] at tot;exact tot
  · intro rate
    let fO:=fun s=>(U∩omissions K c s).card
    have Hfull(q):H q*O q≤H q*(9-H q-Vv q):=Nat.mul_le_mul_left _ (by
      have cut:=omissionBudget K ho pref c q;rw [a] at cut;change H q+Vv q+O q≤9 at cut;omega)
    have Htag(q):H q*T q≤H q*(6-H q):=Nat.mul_le_mul_left _ (by
      have cut:=disjointMarkers (s:=q) (c:=c) ho;rw [k] at cut;change H q+T q≤6 at cut;omega)
    have Hfr(q):H q*fO q≤H q*(3-Vv q):=by
      have dis:Disjoint (fringeHeld K f c q) (U∩omissions K c q):=by
        apply Finset.disjoint_left.mpr;intro p hit miss
        have om:= (Finset.mem_inter.mp miss).2
        unfold omissions at om
        exact (Finset.mem_filter.mp om).2.2.1 (Finset.mem_inter.mp hit).2
      have sub:fringeHeld K f c q ∪ (U∩omissions K c q)⊆U:=Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
      have mass:=Finset.card_le_card sub;rw [Finset.card_union_of_disjoint dis,uc] at mass
      change Vv q+fO q≤3 at mass;exact Nat.mul_le_mul_left _ (by omega)
    obtain ⟨full,tag,fr⟩:=Prices19.actualPrices ho pref R rate.val
    try dsimp only at full tag fr
    change (∑s∈X,H s*O s)≤rate.val*(D.y+D.w)+∑s∈X,premium rate.val A.card (H s) at full
    change (∑s∈X,H s*T s)≤rate.val*D.y+∑s∈X,premium rate.val (paired f).card (H s) at tag
    change (∑s∈X,H s*fO s)≤rate.val*D.w+∑s∈X,(H s-rate.val)*min 5 U.card at fr
    have ac:A.card=9:=a
    rw [ac,sumX (fun s=>premium rate.val 9 (H s))] at full
    rw [k,sumX (fun s=>premium rate.val 6 (H s))] at tag
    rw [uc,sumX (fun s=>(H s-rate.val)*min 5 3)] at fr
    rw [show min 5 3=3 by decide] at fr
    have ts:D.x+D.z=edges A (tagged f (!c)):=splitShore (taggedInCore ho pref c) (tagged f (!c))
    have all:=R.fullDemand ho pref;rw [sumAll,taggedCount ho,k,a,←ts] at all
    have p1:= (R.splitDemand ho pref).1;have p2:=(R.splitDemand ho pref).2
    try dsimp only at p1 p2
    rw [sumAll,k] at p1 p2
    change 48≤D.x+D.z+(H i*O i+H j*O j+∑s∈X,H s*O s) at all
    change 30≤D.z+(H i*T i+H j*T j+∑s∈X,H s*T s) at p1
    change 6*U.card≤D.x+(H i*fO i+H j*fO j+∑s∈X,H s*fO s) at p2
    rw [uc] at p2
    have ai:=Hfull i;have aj:=Hfull j;have bi:=Htag i;have bj:=Htag j;have ci:=Hfr i;have cj:=Hfr j
    change 48≤D.x+D.z+H i*(9-H i-Vv i)+H j*(9-H j-Vv j)+rate.val*(D.y+D.w)+
      (premium rate.val 9 (H x)+premium rate.val 9 (H y)+premium rate.val 9 (H z)) ∧
      30≤D.z+H i*(6-H i)+H j*(6-H j)+rate.val*D.y+
      (premium rate.val 6 (H x)+premium rate.val 6 (H y)+premium rate.val 6 (H z)) ∧
      18≤D.x+H i*(3-Vv i)+H j*(3-Vv j)+rate.val*D.w+
      ((H x-rate.val)*3+(H y-rate.val)*3+(H z-rate.val)*3)
    constructor
    · omega
    constructor <;> omega
  · intro d;have dep:=Six18.primaryDepth R d;rw [sumAll,sumX] at dep;exact dep
end Cached8101.Cross.BlockBudget.Owner19
#print axioms Cached8101.Cross.BlockBudget.Owner19.namedExtra
