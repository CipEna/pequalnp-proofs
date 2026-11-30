import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Obligations
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeLimit
namespace Cached8101.Cross.BlockBudget.Fringe18
open SixCore (core taggedInCore)
open ProfileRoute (h v)
open Restricted (omissions)
attribute [local irreducible] near core vertices pureSigns omissions
set_option maxHeartbeats 1200000

theorem demandCap {K f c i j m cap} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (R:ProfileRoute K f c) (F:FreeRoute K f c R) (k:(paired f).card=7) (a:(core K.A K.B c).card=9)
    (ij:i≠j) (pair:pureSigns K f c={i,j}) (one:mixed K f c={m}) (limit:Allowed K f c 1)
    (thinX:∀s∈unpairedCoreSigns K f c,h K f c s≤cap):
    56≤(actual K f c).z+(actual K f c).x+
      Scheme18.bills (pureItem R F i) (pureItem R F j) (mixItem R F m)+cap*((actual K f c).y+(actual K f c).w):=by
  classical
  let H:=h K f c;let O:=fun s=>(omissions K c s).card;let X:=unpairedCoreSigns K f c
  let D:=actual K f c;let A:=core K.A K.B c
  have tagSplit:D.x+D.z=edges A (tagged f (!c)):=splitShore (taggedInCore ho pref c) (tagged f (!c))
  have frSplit:D.w+D.y=edges A (fringe K f (!c)):=splitShore (taggedInCore ho pref c) _
  have extra:(∑s∈X,H s*O s)≤cap*(D.y+D.w):=by
    calc
      _≤∑s∈X,cap*O s:=Finset.sum_le_sum fun s sm=>Nat.mul_le_mul_right _ (thinX s sm)
      _=cap*∑s∈X,O s:=(Finset.mul_sum ..).symm
      _≤_:=Nat.mul_le_mul_left _ (by
        have xo:=ownerOmitBudget K ho c
        change (∑s∈X,O s)≤edges A (fringe K f (!c)) at xo
        omega)
  have purePay (s):H s*O s≤H s*(9-H s-v K f c s):=by
    have om:=omissionBudget K ho pref c s
    change H s+v K f c s+O s≤(core K.A K.B c).card at om
    exact Nat.mul_le_mul_left _ (by omega)
  have mixPay:H m*O m≤H m:=by
    by_cases zero:H m=0
    · simp [zero]
    have pay:O m≤1:=(limit m (by simp [one])).2 (Nat.pos_of_ne_zero zero)
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (H m) pay
  have dm:=R.fullDemand ho pref
  rw [sumParts K f c,pair,one,Finset.sum_pair ij,Finset.sum_singleton,taggedCount ho,k,a,←tagSplit] at dm
  change 7*(9-1)≤D.x+D.z+((H i*O i+H j*O j)+H m*O m+∑s∈X,H s*O s) at dm
  change 56≤D.z+D.x+(H i*(9-H i-v K f c i)+H j*(9-H j-v K f c j)+H m)+cap*(D.y+D.w)
  have left:=purePay i;have right:=purePay j;omega

theorem twoExtra {α:Type*} [DecidableEq α] {X:Finset α} {N H:α→Nat} (few:X.card≤2)
    (nh:∀s∈X,N s≤H s) (tot:(∑s∈X,N s)=2) (cost:(∑s∈X,en (N s) (H s))≤2)
    {low} (mem:low∈X) (thin:H low≤1):∀s∈X,H s≤3:=by
  classical
  intro s sm
  by_cases eq:s=low
  · simpa [eq] using thin.trans (by decide : 1≤3)
  have sub:({s,low}:Finset α)⊆X:=Finset.insert_subset sm (Finset.singleton_subset_iff.mpr mem)
  have eqX:X={s,low}:=(Finset.eq_of_subset_of_card_le sub (by simpa [Finset.card_pair eq] using few)).symm
  rw [eqX,Finset.sum_pair eq] at tot cost
  have pos:1≤N s:=by have :=nh low mem;omega
  have spend:H s-1≤en (N s) (H s):=by
    change H s-1≤N s*(H s-1)
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (H s-1) pos
  omega

theorem threeCap {K f c i j m} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (R:ProfileRoute K f c) (k:(paired f).card=7) (b:(core K.A K.B (!c)).card=9)
    (ij:i≠j) (pair:pureSigns K f c={i,j}) (one:mixed K f c={m})
    (z:(actual K f c).z=10) (ns:R.n i+R.n j+R.n m=5)
    (es:en (R.n i) (h K f c i)+en (R.n j) (h K f c j)+en (R.n m) (h K f c m)=8)
    {low} (mem:low∈unpairedCoreSigns K f c) (thin:h K f c low≤1):∀s∈unpairedCoreSigns K f c,h K f c s≤3:=by
  have count:=R.toPacking.groupSum;have cost:=R.totalCharges.1
  rw [sumParts K f c,pair,one,Finset.sum_pair ij,Finset.sum_singleton,taggedCount ho,k] at count
  rw [sumParts K f c,pair,one,Finset.sum_pair ij,Finset.sum_singleton] at cost
  change edges (tagged f c) (tagged f (!c))=10 at z
  rw [z] at cost
  let X:=unpairedCoreSigns K f c
  have few:X.card≤(fringe K f (!c)).card:=Finset.card_image_le
  rw [fringeCount ho pref,b,k] at few
  apply twoExtra (N:=R.n) (H:=h K f c) few (fun s _=>Finset.card_le_card (R.groupInHeld s)) _ _ mem thin
  · change R.n i+R.n j+R.n m+(∑s∈X,R.n s)=7 at count;omega
  · change en (R.n i) (h K f c i)+en (R.n j) (h K f c j)+en (R.n m) (h K f c m)+(∑s∈X,en (R.n s) (h K f c s))≤10 at cost;omega
end Cached8101.Cross.BlockBudget.Fringe18
