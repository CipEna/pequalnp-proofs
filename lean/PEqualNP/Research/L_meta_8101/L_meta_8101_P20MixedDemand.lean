import PEqualNP.Research.L_meta_8101.L_meta_8101_P19OwnerPrices
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeLimit
namespace Cached8101.Cross.BlockBudget.Owners20
open SixCore (core taggedInCore)
open ProfileRoute (h v)
open Restricted (omissions)
attribute [local irreducible] vertices near pureSigns core omissions
set_option maxHeartbeats 1700000
/-- Three cuts use one ceiling on actual holders of opposite fringe-owned signs.
They apply to any two-pure, one-mixed shore and make no assumption on the core sizes. -/
theorem mixedDemand {K f c i j m rate} (R:ProfileRoute K f c)
    (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (ij:i≠j) (pair:pureSigns K f c={i,j}) (one:mixed K f c={m})
    (thin:(omissions K c m).card≤1) (cap:∀s∈unpairedCoreSigns K f c,h K f c s≤rate):
    let k:=(paired f).card;let a:=(core K.A K.B c).card;let u:=(fringe K f c).card
    let H:=h K f c;let Vv:=v K f c;let D:=actual K f c
    k*(a-1)≤D.z+D.x+H i*(a-H i-Vv i)+H j*(a-H j-Vv j)+H m*min 1 (a-H m-Vv m)+rate*(D.y+D.w) ∧
    k*(k-1)≤D.z+H i*(k-H i)+H j*(k-H j)+H m*min 1 (k-H m)+rate*D.y ∧
    k*u≤D.x+H i*(u-Vv i)+H j*(u-Vv j)+H m*min 1 (u-Vv m)+rate*D.w:=by
  classical
  dsimp only
  let k:=(paired f).card;let a:=(core K.A K.B c).card;let U:=fringe K f c;let D:=actual K f c
  let H:=h K f c;let Vv:=v K f c;let X:=unpairedCoreSigns K f c
  let O:=fun s=>(omissions K c s).card;let T:=tagMarkers K f c
  let W:=fun s=>(U∩omissions K c s).card
  have parts (g:OperandId 20→Nat):(∑s∈labelsAll K f c,g s)=g i+g j+g m+∑s∈X,g s:=by
    rw [sumParts,pair,Finset.sum_pair ij,one,Finset.sum_singleton]
  have priced (g:OperandId 20→Nat) {B:Nat} (total:(∑s∈X,g s)≤B): (∑s∈X,H s*g s)≤rate*B:=calc
    _ ≤ ∑s∈X,rate*g s:=Finset.sum_le_sum fun s sm=>Nat.mul_le_mul_right _ (cap s sm)
    _ ≤ _:=by rw [←Finset.mul_sum];exact Nat.mul_le_mul_left _ total
  have ts:D.x+D.z=edges (core K.A K.B c) (tagged f (!c)):=splitShore (taggedInCore ho pref c) (tagged f (!c))
  have fs:D.w+D.y=edges (core K.A K.B c) (fringe K f (!c)):=splitShore (taggedInCore ho pref c) (fringe K f (!c))
  have bo:(∑s∈X,O s)≤D.y+D.w:=by rw [Nat.add_comm,fs];exact ownerOmitBudget K ho c
  have po:=priced O bo;have pt:=priced T (markerSum K ho c);have pw:=priced W (Prices19.fringeOmissions (c:=c) ho)
  have lo(s):O s≤a-H s-Vv s:=by
    have n:=omissionBudget K ho pref c s;change H s+Vv s+O s≤a at n;omega
  have lt'(s):T s≤k-H s:=by
    have n:=disjointMarkers (c:=c) (s:=s) ho;change H s+T s≤k at n;omega
  have lw(s):W s≤U.card-Vv s:=by
    have dis:Disjoint (fringeHeld K f c s) (U∩omissions K c s):=Finset.disjoint_left.mpr
      fun _ hold miss=>Restricted.omissionAbsent (Finset.mem_inter.mp miss).2 (Finset.mem_inter.mp hold).2
    have incl:fringeHeld K f c s∪(U∩omissions K c s)⊆U:=Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have n:=Finset.card_le_card incl;rw [Finset.card_union_of_disjoint dis] at n
    change Vv s+W s≤U.card at n;omega
  have lo' {g:OperandId 20→Nat} {p q r fee total base:Nat}
      (ni:g i≤p) (nj:g j≤q) (nm:g m≤r) (maxFee:(∑s∈X,H s*g s)≤fee)
      (dem:total≤base+(∑s∈labelsAll K f c,H s*g s)):
      total≤base+H i*p+H j*q+H m*r+fee:=by
    rw [parts] at dem
    have a:=Nat.mul_le_mul_left (H i) ni;have b:=Nat.mul_le_mul_left (H j) nj;have c:=Nat.mul_le_mul_left (H m) nm;omega
  have full:=R.fullDemand ho pref
  rw [taggedCount ho,←ts,Nat.add_comm D.x D.z] at full
  have ⟨tg,fr⟩:=R.splitDemand ho pref
  exact ⟨lo' (lo i) (lo j) (le_min thin (lo m)) po full,
    lo' (lt' i) (lt' j) (le_min ((Finset.card_le_card Finset.inter_subset_right).trans thin) (lt' m)) pt tg,
    lo' (lw i) (lw j) (le_min ((Finset.card_le_card Finset.inter_subset_right).trans thin) (lw m)) pw fr⟩
end Cached8101.Cross.BlockBudget.Owners20
#print axioms Cached8101.Cross.BlockBudget.Owners20.mixedDemand
