import PEqualNP.Research.L_meta_8101.L_meta_8101_P18SeparatedGroups
namespace Cached8101.Cross.BlockBudget.Fringe18
open SixCore (core)
open ProfileRoute (h v)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 1500000

theorem threeOwnerEnergy {K f c} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (R:ProfileRoute K f c) (few:(unpairedCoreSigns K f c).card≤3):
    2*(∑s∈unpairedCoreSigns K f c,R.n s)≤(∑s∈unpairedCoreSigns K f c,en (R.n s) (h K f c s))+6:=by
  classical
  let X:=unpairedCoreSigns K f c
  have each (s):2*R.n s≤en (R.n s) (h K f c s)+2:=by
    obtain ⟨nh,n3,_⟩:=R.holdBounds ho pref (fun q _=>maxDegree _ q) s
    rcases (show R.n s=0 ∨ R.n s=1 ∨ R.n s=2 ∨ R.n s=3 by omega) with h|h|h|h <;>
      rw [h] at nh ⊢ <;> unfold en <;> omega
  have total:=Finset.sum_le_sum (s:=X) (fun s _=>each s)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at total
  change X.card≤3 at few
  change 2*(∑s∈X,R.n s)≤(∑s∈X,en (R.n s) (h K f c s))+6;omega

theorem noEmptyNarrow {K f c u v'} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (uv:u≠v') (free:freeFor K f c={u,v'}) (fr:(fringe K f c).card=3)
    (F0:ProfileRoute K f c) (F:FreeRoute K f c F0) (Q:ProfileRoute K f (!c)) (zero:(actual K f c).w=0)
    (demand:4≤∑s∈unpairedCoreSigns K f (!c),Q.n s) (wide:2≤v K f c u) (low:F.t u≤1) (high:5≤F.t v'):
    7≤(actual K f c).x:=by
  classical
  have nonempty:1≤v K f c v':=by
    by_contra! n
    have hcap:=uniqueFringeOwners ho pref (c:=c) (i:=u) (j:=v') (by omega) free zero (by omega)
    have limit (s) (sm:s∈unpairedCoreSigns K f (!c)):Q.n s≤1:=(Finset.card_le_card (Q.groupInHeld s)).trans (hcap s sm)
    have sum:=Finset.sum_le_sum (s:=unpairedCoreSigns K f (!c)) limit
    rw [Finset.sum_const,smul_eq_mul,Nat.mul_one] at sum
    have count:(unpairedCoreSigns K f (!c)).card≤(fringe K f c).card:=by
      unfold unpairedCoreSigns;rw [Bool.not_not];exact Finset.card_image_le
    omega
  have eb (s):FreeRoute.b K f c s=v K f c s:=congrArg Finset.card (allClear zero s)
  have b0:0<FreeRoute.b K f c v':=by rw [eb];exact nonempty
  have bound:=(F.limits ho pref v' (fun q _=>maxDegree _ q) (fun q _=>maxDegree _ q)).2.2.2 b0
  have sum:=F.count ho;rw [free,Finset.sum_pair uv,k] at sum
  have t1:F.t u=1:=by omega
  have t5:F.t v'=5:=by omega
  have cost:=(F.totals ho pref).2;rw [free,Finset.sum_pair uv,t1,t5,eb,eb] at cost
  change 1*v K f c u+5*v K f c v'≤(actual K f c).x at cost;omega

theorem separatedTagCost {K f c u v'} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (R:ProfileRoute K f c) (small:(fringe K f (!c)).card=3)
    (uv:u≠v') (pair:pureSigns K f c={u,v'}) (nil:mixed K f c=∅) (un:R.n u≤1) (vh:5≤h K f c v'):
    4≤(actual K f c).z:=by
  let X:=unpairedCoreSigns K f c;let N:=R.n;let H:=h K f c
  have count:=R.toPacking.groupSum;have charge:=R.totalCharges.1
  have sumAll (g:OperandId 20→Nat):(∑s∈labelsAll K f c,g s)=g u+g v'+∑s∈X,g s:=by
    rw [sumParts K f c,pair,nil,Finset.sum_pair uv,Finset.sum_empty,Nat.add_zero]
  rw [sumAll,taggedCount ho,k] at count;rw [sumAll] at charge
  change N u+N v'+(∑s∈X,N s)=6 at count
  change en (N u) (H u)+en (N v') (H v')+(∑s∈X,en (N s) (H s))≤(actual K f c).z at charge
  by_cases assigned:1≤N v'
  · have pay:=Nat.mul_le_mul_right (H v'-1) assigned;rw [Nat.one_mul] at pay
    change H v'-1≤en (N v') (H v') at pay
    change 5≤H v' at vh;omega
  · have xc:X.card≤3:= (show X.card≤(fringe K f (!c)).card from Finset.card_image_le).trans small.le
    have ex:=threeOwnerEnergy ho pref R xc
    change 2*(∑s∈X,N s)≤(∑s∈X,en (N s) (H s))+6 at ex;change N u≤1 at un;omega

theorem separatedSide {K f c} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (lc:(pureSigns K f c).card=2) (rc:(pureSigns K f (!c)).card=2) (zero:(actual K f c).w=0):
    7≤(actual K f c).x ∧ 4≤(actual K f c).z:=by
  classical
  have cnt:=partsCount K ho c
  have nil:mixed K f c=∅:=Finset.card_eq_zero.mp (by omega)
  have nil':mixed K f (!c)=∅:=by rwa [mixed_swap]
  have fr:(fringe K f c).card=3:=by rw [fringeCount ho pref,a,k]
  have fr':(fringe K f (!c)).card=3:=by rw [fringeCount ho pref,b,k]
  obtain ⟨i,j,ij,pair⟩:=Finset.card_eq_two.mp lc
  obtain ⟨x,y,xy,pair'⟩:=Finset.card_eq_two.mp rc
  obtain ⟨R⟩:=getProfile K ho pref c;obtain ⟨F⟩:=blockedFreeRoute K ho pref R
  obtain ⟨Q⟩:=getProfile K ho pref (!c);obtain ⟨G⟩:=blockedFreeRoute K ho pref Q
  have zero':(actual K f (!c)).w=0:=by rw [actualFlip];exact zero
  obtain ⟨u,v,uv,pr,free,wide,one,five,hv,un,vn⟩:=separatedRow ho pref k fr.ge ij pair nil R F zero
  obtain ⟨s,t,st,opp,free',wide',one',five',ht,sn,tn⟩:=separatedRow ho pref k fr'.ge xy pair' nil' Q G zero'
  have nx:=fourClients ho R k uv pr nil un vn;have nx':=fourClients ho Q k st opp nil' sn tn
  have left:=noEmptyNarrow ho pref k uv free fr R F Q zero nx' wide one five
  exact ⟨left,separatedTagCost ho pref k R fr' uv pr nil un hv⟩

theorem separatedEighteen {K f c} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (lc:(pureSigns K f c).card=2) (rc:(pureSigns K f (!c)).card=2) (zero:(actual K f c).w=0):
    7≤(actual K f c).x ∧ 7≤(actual K f c).y ∧ 4≤(actual K f c).z ∧ 18≤edges (core K.A K.B c) (core K.A K.B (!c)):=by
  obtain ⟨left,z⟩:=separatedSide ho pref k a b lc rc zero
  have r:=separatedSide ho pref k b (by simpa only [Bool.not_not] using a) rc (by simpa only [Bool.not_not] using lc)
    (show (actual K f (!c)).w=0 by rw [actualFlip];exact zero)
  rw [actualFlip] at r;have right:7≤(actual K f c).y:=r.1
  have total:=(shape K ho pref c (fun p _=>maxDegree _ p) (fun p _=>maxDegree _ p)).1
  exact ⟨left,right,z,by omega⟩
end Cached8101.Cross.BlockBudget.Fringe18
#print axioms Cached8101.Cross.BlockBudget.Fringe18.separatedEighteen
