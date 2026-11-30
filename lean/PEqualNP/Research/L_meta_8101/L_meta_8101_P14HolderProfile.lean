import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Deficit
namespace Cached8101.Cross.BlockBudget
open SixCore (core taggedInCore)
open ProfileRoute (h v)
open Restricted (omissions)
attribute [local irreducible] near core vertices pureSigns omissions
set_option maxHeartbeats 1400000
def HolderProfile (bank : Bank) (a k j mode p count hc : Nat) (D : Caps) : Prop :=
  ∃r s l b : Item,V3 k (a-k) D r ∧ V3 k (a-k) D s ∧ (p≤1 → s=zero) ∧
    V3 k 0 D l ∧ V3 k 0 D b ∧ (count≤1 → b=zero) ∧ (count=0 → l=zero) ∧ l.h+b.h≤hc ∧ Fits4 bank a k j mode D r s l b ∧
    0<bank j (k-(r.n+s.n+l.n+b.n)) (D.z-(en r.n r.h+en s.n s.h+en l.n l.h+en b.n b.h)) (D.y+D.w) ∧ (l.t-l.g)+(b.t-b.g)≤D.y

theorem holderShore (K : Candidate) {f : V→OperandId 20} (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f)
    (c) {bank : Bank} {mode J Z Omax kmax aCap count}
    (bankOK : BankOK bank aCap kmax 3 J Z Omax)
    (col : ∀q∈core K.A K.B (!c),degree (core K.A K.B c) q≤3)
    (row : ∀q∈core K.A K.B c,degree (core K.A K.B (!c)) q≤3)
    (limit : ∀s∈mixed K f c,mixLimit mode (h K f c s) (omissions K c s).card)
    (ks : (paired f).card≤kmax) (js : (core K.A K.B (!c)).card-(paired f).card≤J)
    (zs : (actual K f c).z≤Z) (os : (actual K f c).y+(actual K f c).w≤Omax)
    (fitsCap:min (core K.A K.B c).card ((paired f).card+(actual K f c).w)≤aCap)
    (few : (pureSigns K f c).card≤2) (active:(activeMix K f c).card=count) (small:count≤2) {hc} (mass:(∑i∈mixed K f c,h K f c i)≤hc) :
    HolderProfile bank (core K.A K.B c).card (paired f).card ((core K.A K.B (!c)).card-(paired f).card)
      mode (pureSigns K f c).card count hc (actual K f c) := by
  classical
  let P:=pureSigns K f c; let M:=mixed K f c; let X:=unpairedCoreSigns K f c; let D:=actual K f c
  let k:=(paired f).card; let A:=core K.A K.B c; let U:=fringe K f c; let Y:=fringe K f (!c)
  let B:=tagged f (!c); let T:=tagged f c; let a:=A.card; let j:=(core K.A K.B (!c)).card-k
  let H:=h K f c; let Vv:=v K f c; let O:=fun s => (omissions K c s).card
  obtain ⟨R⟩:=getProfile K ho pref c; obtain ⟨F⟩:=blockedFreeRoute K ho pref R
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
  have col4:=fun q (qm:q∈core K.A K.B (!c))=>(col q qm).trans (by decide : 3≤4)
  have row4:=fun q (qm:q∈core K.A K.B c)=>(row q qm).trans (by decide : 3≤4)
  obtain ⟨vp,vm,vx⟩:=validSmall K ho pref R F col4 row4 limit
  obtain ⟨vp3,va3⟩:=validRows K ho pref R F col row (show Within D D from ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩)
  have pub (i) (im:i∈P) : V3 k (a-k) D (pi i):=
    ⟨vp i im,vp3 i (Finset.mem_union_left _ (pureSubsetFree im)),va3 i (pureSubsetFree im)⟩
  obtain ⟨r,s,rg,sg,one,sumP⟩:=twoItems P pi (V3 k (a-k) D) (empty3 ..) pub few
  have mx (i) (im:i∈activeMix K f c) : V3 k 0 D (mi i):=by
    have mm:=(Finset.mem_filter.mp im).1; have sf:=(Finset.mem_sdiff.mp mm).1
    exact ⟨(vm i mm).1,primaryZero (vp3 i (Finset.mem_union_left _ sf)),clearZero (va3 i sf)⟩
  obtain ⟨l,b,lg,bg,pad,ssm⟩:=twoItems (activeMix K f c) mi (V3 k 0 D) (empty3 ..) mx (active.le.trans small)
  have sumM (fn:Item→Nat) (fz:fn zero=0) : (∑i∈M,fn (mi i))=fn l+fn b:=
    (sumActive F ho pref fn fz).trans (ssm fn fz)
  have nil (z:count=0) : l=zero:=by
    have none : activeMix K f c=∅:=Finset.card_eq_zero.mp (active.trans z)
    let test (v:Item):Nat:=if v=zero then 0 else 1
    have hit:=ssm test (by simp [test])
    rw [none,Finset.sum_empty] at hit
    by_contra ne; have bad : test l=1:=by simp [test,ne]
    omega
  have wh:=sumM Item.h rfl
  change (∑i∈mixed K f c,h K f c i)=l.h+b.h at wh
  refine ⟨r,s,l,b,rg,sg,one,lg,bg,fun u=>pad (active.le.trans u),nil,wh ▸ mass,?_⟩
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
  let spent:=en r.n r.h+en s.n s.h+en l.n l.h+en b.n b.h
  have ceiling:=bankSound X N H O bankOK (fun i im => by
      obtain ⟨n3,nh,hk,dc,three,oh,od⟩:=vx i im
      have gap:=ownerHolderOmissions K ho c im
      have lim:=R.holdBounds ho pref col i
      have smallD:=ownerOmitPoint K ho c col im
      change H i+O i≤k+D.w at gap
      exact ⟨n3,nh,hk.trans ks,fun pos=>(Nat.le_add_right _ _).trans (lim.2.2.1 pos),three,
        (le_min oh gap).trans fitsCap,smallD⟩)
    (j:=j) (e:=D.z-spent) (b:=D.y+D.w) (xcard.trans yc.le) js (show nx≤kmax by change k≤kmax at ks; omega)
    (show ex≤D.z-spent by dsimp only [spent]; omega) (Nat.le_trans (Nat.sub_le ..) zs)
    (by rw [←frSplit] at xo; omega) os
  change dx+1≤bank j nx (D.z-spent) (D.y+D.w) at ceiling
  have nc : nx=k-(r.n+s.n+l.n+b.n):=by omega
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
  · change Fits4 bank a k j mode D r s l b
    unfold Fits4
    refine ⟨by omega,by omega,ph,pv,pg,pb,by omega,pF,by omega,fF,?_⟩
    change k*(a-1)+1≤D.z+D.x+pc r+pc s+mc l+mc b+bank j (k-(r.n+s.n+l.n+b.n)) (D.z-spent) (D.y+D.w)
    omega
  · constructor
    · change 0<bank j (k-(r.n+s.n+l.n+b.n)) (D.z-spent) (D.y+D.w)
      omega
    · let defic (i:Item):=i.t-i.g
      have bound:=F.missingAssignments ho pref
      have sub:=Finset.sum_le_sum_of_subset (f:=fun s=>F.t s-FreeRoute.g K f c s)
        (show M⊆freeFor K f c from Finset.sdiff_subset)
      have val:(∑i∈M,defic (mi i))≤D.y:=sub.trans bound
      rw [sumM defic rfl] at val
      exact val
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.holderShore
