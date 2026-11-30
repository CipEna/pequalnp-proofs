import PEqualNP.Research.L_meta_8101.L_meta_8101_P17FiveRows
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TaggedCuts
namespace Cached8101.Cross.BlockBudget.Five17
open SixCore (core taggedInCore)
open ProfileRoute (h v)
open Restricted (omissions)
attribute [local irreducible] near core vertices pureSigns omissions
set_option maxHeartbeats 1400000
theorem namedFullShore (K : Candidate) {f : V→OperandId 20} (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f)
    (c) {bank : Bank} {mode J Z Omax kmax}
    (bankOK : BankOK bank (core K.A K.B c).card kmax 5 J Z Omax)
    (col : ∀q∈core K.A K.B (!c),degree (core K.A K.B c) q≤5)
    (row : ∀q∈core K.A K.B c,degree (core K.A K.B (!c)) q≤5)
    (limit : ∀s∈mixed K f c,mixLimit mode (h K f c s) (omissions K c s).card)
    (ks : (paired f).card≤kmax) (js : (core K.A K.B (!c)).card-(paired f).card≤J)
    (zs : (actual K f c).z≤Z) (os : (actual K f c).y+(actual K f c).w≤Omax)
    {i j' u:OperandId 20} (different:i≠j') (pair:pureSigns K f c={i,j'}) (one:mixed K f c={u})
    (R:ProfileRoute K f c) (F:FreeRoute K f c R):
    Valid (paired f).card ((core K.A K.B c).card-(paired f).card) (actual K f c) (pureItem R F i) ∧
    Valid (paired f).card ((core K.A K.B c).card-(paired f).card) (actual K f c) (pureItem R F j') ∧
    Valid (paired f).card 0 (actual K f c) (mixItem R F u) ∧
    Fits bank (core K.A K.B c).card (paired f).card ((core K.A K.B (!c)).card-(paired f).card)
      mode (actual K f c) (pureItem R F i) (pureItem R F j') (mixItem R F u) ∧
    TagFit bank (paired f).card ((core K.A K.B (!c)).card-(paired f).card) mode (actual K f c)
      (pureItem R F i) (pureItem R F j') (mixItem R F u) := by
  classical
  let P:=pureSigns K f c; let M:=mixed K f c; let X:=unpairedCoreSigns K f c; let D:=actual K f c
  let k:=(paired f).card; let A:=core K.A K.B c; let U:=fringe K f c; let Y:=fringe K f (!c)
  let B:=tagged f (!c); let T:=tagged f c; let a:=A.card; let j:=(core K.A K.B (!c)).card-k
  let H:=h K f c; let Vv:=v K f c; let O:=fun s => (omissions K c s).card
  let N:=R.n; let TT:=F.t; let G:=FreeRoute.g K f c; let I:=FreeRoute.b K f c
  let pi:=pureItem R F; let mi:=mixItem R F
  have cnt (s) : (fringe K f s).card=(core K.A K.B s).card-k:=by
    unfold fringe; rw [Finset.card_sdiff_of_subset (taggedInCore ho pref s),taggedCount ho]
  have uc : U.card=a-k:=cnt c; have yc : Y.card=j:=cnt (!c)
  have tc : T.card=k:=taggedCount ho c
  have freeParts (g : OperandId 20→Nat) : (∑s∈freeFor K f c,g s)=(∑s∈P,g s)+∑s∈M,g s:=by
    have q:=Finset.sum_sdiff (f:=g) (pureSubsetFree (K:=K) (f:=f) (c:=c))
    exact q.symm.trans (Nat.add_comm _ _)
  have tagSplit : D.x+D.z=edges A B:=splitShore (taggedInCore ho pref c) B
  have frSplit : D.w+D.y=edges A Y:=splitShore (taggedInCore ho pref c) _
  obtain ⟨vp,vm,vx⟩:=validSmall K ho pref R F col row limit
  let r:=pi i;let s:=pi j';let l:=mi u
  have sumP (g:Item→Nat) (_:g zero=0):(∑v∈P,g (pi v))=g r+g s:=by
    simp only [P,pair,Finset.sum_pair different];rfl
  have sumM (g:Item→Nat) (_:g zero=0):(∑v∈M,g (mi v))=g l:=by
    simp only [M,one,Finset.sum_singleton];rfl
  refine ⟨vp i (by simp [pair]),vp j' (by simp [pair]),(vm u (by simp [one])).1,?_⟩
  have primaryN:=R.toPacking.groupSum; rw [sumParts K f c] at primaryN
  have freeN:=F.count ho; rw [freeParts] at freeN
  have eb:=R.totalCharges; have cb:=F.totals ho pref
  have primaryE:=eb.1; rw [sumParts K f c] at primaryE
  have freeE:=cb.1; rw [freeParts] at freeE
  have pF : (∑i∈P,N i*Vv i)≤D.x:=(Finset.sum_le_sum_of_subset (pureSubsetFree.trans Finset.subset_union_left)).trans eb.2
  have fF : (∑i∈P,TT i*I i)≤D.x:=(Finset.sum_le_sum_of_subset pureSubsetFree).trans cb.2
  obtain ⟨ph,pv⟩:=pureNeeds K ho pref c
  obtain ⟨pg,pb⟩:=FreeRoute.pureCover K ho pref c
  let nx:=∑i∈X,N i; let ex:=∑i∈X,en (N i) (H i); let dx:=∑i∈X,H i*O i
  change (∑i∈P,(pi i).n)+(∑i∈M,(mi i).n)+nx=T.card at primaryN
  rw [sumP Item.n rfl,sumM Item.n rfl,tc] at primaryN
  change (∑i∈P,(pi i).t)+(∑i∈M,(mi i).t)=k at freeN
  rw [sumP Item.t rfl,sumM Item.t rfl] at freeN
  change (∑i∈P,en (pi i).n (pi i).h)+(∑i∈M,en (mi i).n (mi i).h)+ex≤D.z at primaryE
  rw [sumP (fun i => en i.n i.h) rfl,sumM (fun i => en i.n i.h) rfl] at primaryE
  change (∑i∈P,ce (pi i).t (pi i).g)+(∑i∈M,ce (mi i).t (mi i).g)≤D.z at freeE
  rw [sumP (fun i => ce i.t i.g) rfl,sumM (fun i => ce i.t i.g) rfl] at freeE
  change (∑i∈P,(pi i).n*(pi i).v)≤D.x at pF
  change (∑i∈P,(pi i).t*(pi i).b)≤D.x at fF
  rw [sumP (fun i=>i.n*i.v) rfl] at pF; rw [sumP (fun i=>i.t*i.b) rfl] at fF
  change T.card≤∑i∈P,(pi i).h at ph; rw [tc,sumP Item.h rfl] at ph
  change U.card≤∑i∈P,(pi i).v at pv; rw [uc,sumP Item.v rfl] at pv
  change k≤(∑i∈P,(pi i).g)+D.y at pg; rw [sumP Item.g rfl] at pg
  change U.card≤(∑i∈P,(pi i).b)+D.w at pb; rw [uc,sumP Item.b rfl] at pb
  have xo:=ownerOmitBudget K ho c; change (∑i∈X,O i)≤edges A Y at xo
  have xcard : X.card≤Y.card:=Finset.card_image_le
  let spent:=en r.n r.h+en s.n s.h+en l.n l.h
  have ceiling:=bankSound X N H O bankOK (fun i im => by
      obtain ⟨n3,nh,hk,dc,three,oh,od⟩:=vx i im
      exact ⟨n3,nh,hk.trans ks,dc,three,oh,od⟩)
    (j:=j) (e:=D.z-spent) (b:=D.y+D.w) (xcard.trans yc.le) js (show nx≤kmax by change k≤kmax at ks; omega)
    (show ex≤D.z-spent by dsimp only [spent]; omega) (Nat.le_trans (Nat.sub_le ..) zs)
    (by rw [←frSplit] at xo; omega) os
  change dx+1≤bank j nx (D.z-spent) (D.y+D.w) at ceiling
  have nc : nx=k-(r.n+s.n+l.n):=by omega
  rw [nc] at ceiling
  let pc (i : Item):=i.h*(a-i.h-i.v)
  let mc (i : Item):=i.h*min mode (a-i.h)
  have ppay : (∑i∈P,H i*O i)≤∑i∈P,pc (pi i):=by
    apply Finset.sum_le_sum; intro i _
    have om:=omissionBudget K ho pref c i
    change H i+Vv i+O i≤a at om
    exact Nat.mul_le_mul_left _ (show O i≤a-H i-Vv i by omega)
  have mpay : (∑i∈M,H i*O i)≤∑i∈M,mc (mi i):=by
    apply Finset.sum_le_sum; intro i im
    change H i*O i≤H i*min mode (a-H i)
    by_cases empty : H i=0
    · simp [empty]
    have om:=omissionBudget K ho pref c i
    change H i+Vv i+O i≤a at om
    exact Nat.mul_le_mul_left _ (le_min ((limit i im).2 (Nat.pos_of_ne_zero empty)) (by omega))
  rw [sumP pc (Nat.zero_mul _)] at ppay; rw [sumM mc (Nat.zero_mul _)] at mpay
  have dm:=R.fullDemand ho pref; rw [sumParts K f c] at dm
  change T.card*(a-1)≤edges A B+((∑i∈P,H i*O i)+(∑i∈M,H i*O i)+dx) at dm
  rw [tc,←tagSplit] at dm
  constructor
  · change Fits bank a k j mode D r s l
    unfold Fits
    refine ⟨freeN,by omega,ph,pv,pg,pb,by omega,pF,freeE,fF,?_⟩
    change k*(a-1)+1≤D.z+D.x+pc r+pc s+mc l+bank j (k-(r.n+s.n+l.n)) (D.z-spent) (D.y+D.w)
    omega
  · let Tm:=tagMarkers K f c
    have dis (u):H u+Tm u≤k:=disjointMarkers ho
    have sub (u):Tm u≤O u:=Finset.card_le_card (Finset.inter_subset_right : tagOmit K f c u ⊆ omissions K c u)
    have ceiling':=bankSound X N H Tm bankOK (fun i im => by
        obtain ⟨n3,nh,hk,dc,three,oh,od⟩:=vx i im
        exact ⟨n3,nh,hk.trans ks,dc,three,(Nat.add_le_add_left (sub i) _).trans oh,(sub i).trans od⟩)
      (j:=j) (e:=D.z-spent) (b:=D.y) (xcard.trans yc.le) js (show nx≤kmax by change k≤kmax at ks;omega)
      (show ex≤D.z-spent by dsimp only [spent];omega) (Nat.le_trans (Nat.sub_le ..) zs)
      (markerSum K ho c) ((Nat.le_add_right _ _).trans os)
    change (∑i∈X,H i*Tm i)+1≤bank j nx (D.z-spent) D.y at ceiling'
    rw [nc] at ceiling'
    let pt (i:Item):=i.h*(k-i.h)
    let mt (i:Item):=i.h*min mode (k-i.h)
    have tp:(∑i∈P,H i*Tm i)≤∑i∈P,pt (pi i):=by
      apply Finset.sum_le_sum;intro i im
      change H i*Tm i≤H i*(k-H i)
      exact Nat.mul_le_mul_left _ (by have :=dis i;omega)
    have tm:(∑i∈M,H i*Tm i)≤∑i∈M,mt (mi i):=by
      apply Finset.sum_le_sum;intro i im
      change H i*Tm i≤H i*min mode (k-H i)
      by_cases h:H i=0
      · simp [h]
      exact Nat.mul_le_mul_left _ (le_min ((sub i).trans ((limit i im).2 (Nat.pos_of_ne_zero h))) (by have :=dis i;omega))
    rw [sumP pt (Nat.zero_mul _)] at tp;rw [sumM mt (Nat.zero_mul _)] at tm
    have need: k*(k-1)≤D.z+∑i∈labelsAll K f c,H i*Tm i:=(R.splitDemand ho pref).1
    rw [sumParts] at need
    change k*(k-1)≤D.z+((∑i∈P,H i*Tm i)+(∑i∈M,H i*Tm i)+(∑i∈X,H i*Tm i)) at need
    change k*(k-1)+1≤D.z+pt r+pt s+mt l+bank j (k-(r.n+s.n+l.n)) (D.z-spent) D.y
    omega
end Cached8101.Cross.BlockBudget.Five17
#print axioms Cached8101.Cross.BlockBudget.Five17.namedFullShore
