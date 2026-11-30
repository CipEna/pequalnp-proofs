import PEqualNP.Research.L_meta_8101.L_meta_8101_P20SevenEligibility
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20MixedDemand
namespace Cached8101.Cross.BlockBudget.Owners20.Seven
open SixCore (core coreMem)
open ProfileRoute (h v)
open SqCert17 (pr ba balanced)
attribute [local irreducible] vertices near pureSigns core
set_option maxHeartbeats 1800000
theorem input {K f c m} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=7) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (pure:(pureSigns K f c).card=2) (one:mixed K f c={m}) (used:0<h K f c m) (thin:Allowed K f c 1):
    Nonempty (Physical (actual K f c) (decide (v K f c m=0)) (decide (v K f (!c) m=0))
      (peak K f c) (peak K f (!c))):=by
  classical
  obtain ⟨i,j,ij,pair⟩:=Finset.card_eq_two.mp pure
  have uc:(fringe K f c).card=2:=by rw [Fringe18.fringeCount ho pref,a,k]
  obtain ⟨p,q,pq,other⟩:=Finset.card_eq_two.mp
    (show (fringe K f (!c)).card=2 by rw [Fringe18.fringeCount ho pref,b,k])
  have col {t} (tm:t∈fringe K f (!c)):color t=(!c):=(coreMem.mp (Finset.mem_sdiff.mp tm).1).1
  have pm:p∈fringe K f (!c):=other ▸ Finset.mem_insert_self ..
  have qm:q∈fringe K f (!c):=other ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have ne:f p≠f q:=fun same=>pq (sameOwnerInjective ho ((col pm).trans (col qm).symm) same)
  have X:unpairedCoreSigns K f c={f p,f q}:=by
    change (fringe K f (!c)).image f=_;rw [other,Finset.image_insert,Finset.image_singleton]
  obtain ⟨R⟩:=getProfile K ho pref c;obtain ⟨F⟩:=blockedFreeRoute K ho pref R
  let A:=pureItem R F i;let B:=pureItem R F j;let M:=mixItem R F m;let D:=actual K f c
  let H:=h K f c;let Vv:=v K f c;let n:=R.n
  let top:=peak K f c
  have bound (s):H s≤7:=(Finset.card_le_card Finset.inter_subset_left).trans_eq ((taggedCount ho c).trans k)
  have eq:top=max (H (f p)) (H (f q)):=by simp [top,peak,X,H,Finset.sup_insert,Finset.sup_singleton]
  have mt:m∈mixed K f c:=one ▸ Finset.mem_singleton_self _
  have cols (c:Bool) (y:V) (_:y∈core K.A K.B (!c)):degree (core K.A K.B c) y≤5:=maxDegree _ _
  obtain ⟨vp,vm,_⟩:=Five17.validSmall K ho pref R F (cols c) (fun y _=>maxDegree _ y) thin
  rw [k,a] at vp;rw [k] at vm
  have all (g:OperandId 20→Nat):(∑s∈labelsAll K f c,g s)=g i+g j+g m+(g (f p)+g (f q)):=by
    rw [sumParts,pair,Finset.sum_pair ij,one,Finset.sum_singleton,X,Finset.sum_pair ne]
  have ns:=R.toPacking.groupSum;change (∑s∈labelsAll K f c,n s)=(tagged f c).card at ns
  rw [all,taggedCount ho,k] at ns
  obtain ⟨en0,ex⟩:=R.totalCharges
  change (∑s∈labelsAll K f c,en (n s) (H s))≤D.z at en0
  change (∑s∈labelsAll K f c,n s*Vv s)≤D.x at ex
  rw [all] at en0 ex
  obtain ⟨tag,fr⟩:=pureNeeds K ho pref c;rw [taggedCount ho,k,pair,Finset.sum_pair ij] at tag
  rw [uc,pair,Finset.sum_pair ij] at fr
  have hb (s):=R.holdBounds ho pref (cols c) s
  obtain ⟨ah,ac,a1,a2⟩:=hb (f p);obtain ⟨bh,bc,b1,b2⟩:=hb (f q)
  have E:=extraBound ac bc (bound _) (bound _) ah bh
    (fun x=>(Nat.le_add_right _ _).trans (a1 x)) (fun x=>(Nat.le_add_right _ _).trans (b1 x))
    (fun x=>(Nat.le_add_right _ _).trans (a2 x)) (fun x=>(Nat.le_add_right _ _).trans (b2 x))
  change expCost (n (f p)+n (f q)) (max (H (f p)) (H (f q)))≤en (n (f p)) (H (f p))+en (n (f q)) (H (f q)) at E
  rw [←eq,show n (f p)+n (f q)=7-(n i+n j+n m) by omega] at E
  have bills:=mixedDemand R ho pref ij pair one ((thin m mt).2 used) (fun s sm=>Finset.le_sup (f:=H) sm)
  dsimp only at bills;rw [k,a,uc] at bills
  have count:=F.count ho;rw [freePair ij pair one,k] at count
  obtain ⟨tg,ff⟩:=FreeRoute.pureCover K ho pref c
  rw [k,pair,Finset.sum_pair ij] at tg;rw [uc,pair,Finset.sum_pair ij] at ff
  obtain ⟨ee,fb⟩:=F.totals ho pref;rw [freePair ij pair one] at ee fb
  have back:=eligibility F ho pref k ij pair one;dsimp only at back
  have v2:Vv m≤2:=(Finset.card_le_card (Finset.inter_subset_left:fringeHeld K f c m⊆fringe K f c)).trans_eq uc
  have hn:n i+n j+n m≤7:=by omega
  have xx:n i*Vv i+n j*Vv j+n m*Vv m≤D.x:=by omega
  have zz:en (n i) (H i)+en (n j) (H j)+en (n m) (H m)+expCost (7-(n i+n j+n m)) top≤D.z:=by omega
  refine ⟨⟨A,B,M,⟨Vv m,Nat.lt_succ_of_le v2⟩,rfl,(by change top≤7;rw [eq];exact max_le (bound _) (bound _)),
    vp i (pair ▸ Finset.mem_insert_self ..),vp j (pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
    (vm m mt).1,⟨hn,tag,fr,?_,used,?_⟩,⟨zz,xx,bills⟩,⟨⟨count,tg,ff,ee,?_⟩,back.1,?_⟩,back.2.2⟩⟩
  · change n i*Vv i+n j*Vv j≤D.x;omega
  · change en (n i) (H i)+en (n j) (H j)+en (n m) (H m)≤D.z;omega
  · change F.t i*FreeRoute.b K f c i+F.t j*FreeRoute.b K f c j+F.t m*0≤D.x
    rw [Nat.mul_zero,Nat.add_zero]
    exact (Nat.le_add_right _ _).trans fb
  · have cover:=back.2.1;rw [uc] at cover;exact cover
end Cached8101.Cross.BlockBudget.Owners20.Seven
#print axioms Cached8101.Cross.BlockBudget.Owners20.Seven.input
