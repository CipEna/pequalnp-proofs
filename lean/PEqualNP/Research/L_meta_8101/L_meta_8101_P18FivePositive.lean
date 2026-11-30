import PEqualNP.Research.L_meta_8101.L_meta_8101_P18ThinDemand
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18SixPhysical
namespace Cached8101.Cross.BlockBudget.Six18
open SixCore (core)
open ProfileRoute (h)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 1600000
theorem fivePositive {K f c i j} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (ij:i≠j) (pair:pureSigns K f c={i,j}) (nil:mixed K f c=∅)
    (R:ProfileRoute K f c) (F:FreeRoute K f c R) (alloc:actual K f c=six ∨ actual K f c=seven):
    5≤dep f c 1:=by
  classical
  let D:=actual K f c;let r:=pureItem R F i;let s:=pureItem R F j
  have data:resultRow D r s:=physically ho pref k a b ij pair nil R F alloc
  obtain ⟨⟨rh,sh,no⟩,_⟩:=data
  by_contra! few
  obtain ⟨u,v,w,uv,uw,vw,X,un,uh,vn,vh⟩:=twoThin ho pref R k b pair nil ⟨rh,sh⟩ (by omega)
  let n:=R.n w;let H:=h K f c w
  obtain ⟨nh,n3,_,cap⟩:=R.holdBounds ho pref (fun q _=>maxDegree _ q) w
  have h6:H≤6:=(Finset.card_le_card (Finset.inter_subset_left : tagHeld K f c w⊆tagged f c)).trans ((taggedCount ho c).trans k).le
  apply no ⟨n,Nat.lt_succ_of_le n3⟩ ⟨H,Nat.lt_succ_of_le h6⟩
  have sumAll (g:OperandId 20→Nat):(∑t∈labelsAll K f c,g t)=g i+g j+(g u+g v+g w):=by
    rw [sumParts K f c,pair,nil,Finset.sum_pair ij,X]
    simp [Finset.sum_insert,uv,uw,vw,Nat.add_assoc]
  have total:=R.toPacking.groupSum;rw [sumAll,taggedCount ho,k] at total
  change r.n+s.n+(R.n u+R.n v+n)=6 at total
  have cost:=R.totalCharges.1;rw [sumAll,uh,vh] at cost
  change en r.n r.h+en s.n s.h+(R.n u*(1-1)+R.n v*(1-1)+en n H)≤D.z at cost
  have b1:=Bare16.firstLayer F ho pref;rw [pair,Finset.sum_pair ij] at b1
  change supp r+supp s≤dep f c 1 at b1
  have thresholds (d):mark d r+mark d s+hi d n H≤dep f c d:=by
    have step:=primaryDepth R d;rw [sumAll] at step
    change mark d r+mark d s+(hi d (R.n u) (h K f c u)+hi d (R.n v) (h K f c v)+hi d n H)≤dep f c d at step
    omega
  have peak' (o):peak (pureItem R F o)≤dep f c 2:=by
    change (if 2<FreeRoute.g K f c o then F.t o else 0)≤_
    split
    · rename_i big;exact backupDepth F ho pref big
    · exact Nat.zero_le _
  have peak2:max (peak r) (peak s)≤dep f c 2:=max_le (peak' i) (peak' j)
  have ds:dep f c 1+dep f c 2+dep f c 3≤D.z:=threeDepths _ _
  obtain ⟨om,tm⟩:=thinDemands ho pref k a R F ij pair nil uv uw vw X uh vh
  refine ⟨by change 2+r.n+s.n+n=6;omega,nh,fun n2=>(Nat.le_add_right _ _).trans (cap n2),?_,?_,om,tm,?_⟩
  · simpa only [Nat.sub_self,Nat.mul_zero,Nat.zero_add] using cost
  · exact b1.trans (by omega)
  · have p1:=thresholds 1;have p3:=thresholds 3
    change mark 1 r+mark 1 s+hi 1 n H+max (peak r) (peak s)+mark 3 r+mark 3 s+hi 3 n H≤D.z
    omega

theorem transfer {K f c i j} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (ij:i≠j) (pair:pureSigns K f c={i,j})
    (R:ProfileRoute K f c) (F:FreeRoute K f c R) (opp:5≤dep f (!c) 1):
    let r:=pureItem R F i;let s:=pureItem R F j;let D:=actual K f c
    5+inTwo D r s+inThree r s≤D.z:=by
  classical
  let X:=tagged f c;let Y:=tagged f (!c);let D:=actual K f c
  have one:5≤(depth Y X 1).card:=by simpa only [dep,Bool.not_not] using opp
  have incBound (o d):inc d (pureItem R F o)≤(depth Y X d).card:=by
    change (if d<F.t o then FreeRoute.g K f c o else 0)≤_
    split
    · rename_i large;exact F.clearedDepth ho pref large
    · exact Nat.zero_le _
  have both:(if 3≤F.t i ∧ 3≤F.t j then 6-D.y else 0)≤(depth Y X 2).card:=by
    split
    · rename_i large
      have hg:Bare16.goal 1 0 (∑s∈pureSigns K f c,Bare16.metric 1 (Bare16.pureBack F s)):=by
        rw [pair,Finset.sum_pair ij]
        change (if F.t i<3 then 1 else 0)+(if F.t j<3 then 1 else 0)=0
        simp only [if_neg (Nat.not_lt.mpr large.1),if_neg (Nat.not_lt.mpr large.2)]
      have v:=Bare16.secondLayer F ho pref hg
      change (paired f).card≤(depth Y X 2).card+D.y at v
      omega
    · exact Nat.zero_le _
  have t2:inTwo D (pureItem R F i) (pureItem R F j)≤(depth Y X 2).card:=max_le (max_le (incBound i 2) (incBound j 2)) both
  have t3:inThree (pureItem R F i) (pureItem R F j)≤(depth Y X 3).card:=max_le (incBound i 3) (incBound j 3)
  have budget:=threeDepths Y X;rw [symmetric Y X] at budget
  exact (Nat.add_le_add (Nat.add_le_add one t2) t3).trans budget
end Cached8101.Cross.BlockBudget.Six18
