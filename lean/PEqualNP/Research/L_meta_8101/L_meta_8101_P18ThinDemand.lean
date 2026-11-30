import PEqualNP.Research.L_meta_8101.L_meta_8101_P18OwnerDepth
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18SixTests
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TaggedCuts
namespace Cached8101.Cross.BlockBudget.Six18
open SixCore (core taggedInCore)
open Restricted (omissions)
open ProfileRoute (h v)
attribute [local irreducible] near core vertices omissions pureSigns
set_option maxHeartbeats 1500000

theorem capThree {x y z H O a:Nat} (total:x+y+z≤O) (cap:z≤a-H) (degree:z≤5):x+y+H*z≤pay2 H a O:=by
  unfold pay2
  have le:z≤min O (min (a-H) 5):=le_min (by omega) (le_min cap degree)
  have mul:=Nat.mul_le_mul_left (H-1) le
  by_cases zero:H=0
  · simp [zero];omega
  have rep:H=(H-1)+1:=by omega
  have eq:H*z=(H-1)*z+z:=by calc
    H*z=((H-1)+1)*z:=congrArg (fun n=>n*z) rep
    _=_:=Nat.succ_mul _ _
  omega

theorem thinDemands {K f c i j u v' w} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9)
    (R:ProfileRoute K f c) (F:FreeRoute K f c R)
    (ij:i≠j) (pair:pureSigns K f c={i,j}) (nil:mixed K f c=∅)
    (uv:u≠v') (uw:u≠w) (vw:v'≠w) (X:unpairedCoreSigns K f c={u,v',w})
    (uh:h K f c u=1) (vh:h K f c v'=1):
    let r:=pureItem R F i;let s:=pureItem R F j;let H:=h K f c w;let D:=actual K f c
    (48≤D.z+D.x+r.h*(9-r.h-r.v)+s.h*(9-s.h-s.v)+pay2 H 9 (D.y+D.w)) ∧
    (30≤D.z+r.h*(6-r.h)+s.h*(6-s.h)+pay2 H 6 D.y):=by
  classical
  let H:=h K f c;let Vv:=v K f c;let O:=fun s=>(omissions K c s).card;let T:=tagMarkers K f c
  let D:=actual K f c
  have sumX (f':OperandId 20→Nat):(∑s∈unpairedCoreSigns K f c,f' s)=f' u+f' v'+f' w:=by
    simp [X,Finset.sum_insert,uv,uw,vw,Nat.add_assoc]
  have sumAll (f':OperandId 20→Nat):(∑s∈labelsAll K f c,f' s)=f' i+f' j+(f' u+f' v'+f' w):=by
    rw [sumParts K f c,pair,nil,Finset.sum_pair ij,sumX,Finset.sum_empty,Nat.add_zero]
  have tagSplit:D.x+D.z=edges (core K.A K.B c) (tagged f (!c)):=splitShore (taggedInCore ho pref c) (tagged f (!c))
  have frSplit:D.w+D.y=edges (core K.A K.B c) (fringe K f (!c)):=splitShore (taggedInCore ho pref c) (fringe K f (!c))
  have bound (q):H q+Vv q+O q≤9:=by simpa only [←a] using omissionBudget K ho pref c q
  have boundT (q):H q+T q≤6:=by simpa only [←k] using disjointMarkers (s:=q) ho
  have wm:w∈unpairedCoreSigns K f c:=by simp [X]
  have deg:O w≤5:=ownerOmitPoint K ho c (fun q _=>maxDegree _ q) wm
  have ts:T w≤O w:=Finset.card_le_card (Finset.inter_subset_right : tagOmit K f c w⊆omissions K c w)
  have os:=ownerOmitBudget K ho c;rw [sumX,←frSplit] at os
  have mt:=markerSum K ho c;rw [sumX] at mt
  have fu:O u+O v'+H w*O w≤pay2 (H w) 9 (D.y+D.w):=by
    apply capThree _ _ deg
    · change O u+O v'+O w≤D.w+D.y at os;omega
    · have :=bound w;omega
  have ft:T u+T v'+H w*T w≤pay2 (H w) 6 D.y:=capThree mt (by have :=boundT w;omega) (ts.trans deg)
  have om (q):H q*O q≤H q*(9-H q-Vv q):=Nat.mul_le_mul_left _ (by have :=bound q;omega)
  have tm (q):H q*T q≤H q*(6-H q):=Nat.mul_le_mul_left _ (by have :=boundT q;omega)
  have dm:=R.fullDemand ho pref
  rw [sumAll,taggedCount ho,k,a,←tagSplit] at dm
  change 6*(9-1)≤D.x+D.z+(H i*O i+H j*O j+(h K f c u*O u+h K f c v'*O v'+H w*O w)) at dm
  rw [uh,vh,Nat.one_mul,Nat.one_mul] at dm
  have need: (paired f).card*((paired f).card-1)≤D.z+∑s∈labelsAll K f c,h K f c s*tagMarkers K f c s:=(R.splitDemand ho pref).1
  rw [sumAll,k,uh,vh,Nat.one_mul,Nat.one_mul] at need
  change 6*(9-1)≤D.x+D.z+(H i*O i+H j*O j+(O u+O v'+H w*O w)) at dm
  change 6*(6-1)≤D.z+(H i*T i+H j*T j+(T u+T v'+H w*T w)) at need
  change (48≤D.z+D.x+H i*(9-H i-Vv i)+H j*(9-H j-Vv j)+pay2 (H w) 9 (D.y+D.w)) ∧
    30≤D.z+H i*(6-H i)+H j*(6-H j)+pay2 (H w) 6 D.y
  have oi:=om i;have oj:=om j;have ti:=tm i;have tj:=tm j
  constructor <;> omega
end Cached8101.Cross.BlockBudget.Six18
