import PEqualNP.Research.L_meta_8101.L_meta_8101_P16BareRows
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16ThreeRows
namespace Cached8101.Cross.BlockBudget.Bare16
open SixCore (core taggedInCore)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1300000
private theorem listSums {ι:Type} [DecidableEq ι] (S:Finset ι) (f:ι→BRow):
    ∃L:List BRow,L.length=S.card ∧ (∀r∈L,∃i∈S,f i=r) ∧ ∀g:BRow→Nat,mass L g=∑i∈S,g (f i):=by
  classical
  induction S using Finset.induction_on with
  | empty=>exact ⟨[],rfl,by simp,by simp [mass]⟩
  | @insert i S no ih=>
    obtain ⟨L,len,cover,sum⟩:=ih
    refine ⟨f i::L,by simp [len,no],?_,?_⟩
    · intro r rm;rcases List.mem_cons.mp rm with eq|mem
      · exact ⟨i,Finset.mem_insert_self ..,eq.symm⟩
      · obtain ⟨j,jm,e⟩:=cover r mem;exact ⟨j,Finset.mem_insert_of_mem jm,e⟩
    · intro g;simp only [mass,List.map_cons,List.sum_cons,Finset.sum_insert no];rw [←sum g]
abbrev ofItem (i:Item):BRow:=⟨i.t,i.g,i.b⟩
theorem locOf {k u D i} (v:Three.Valid k u D i):loc k u D (ofItem i):=by
  obtain ⟨hh,vv,_,th,gh,bv,_,cf⟩:=v
  obtain ⟨hg,_,e,x,other⟩:=cf
  exact ⟨th.trans hh,gh.trans hh,bv.trans vv,th.trans hg,max_le (th.trans hg) (Nat.le_add_right _ _),
    Nat.le_add_right _ _,e,x,other⟩
noncomputable abbrev pureBack {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R) (s:OperandId 20):BRow:=
  ⟨F.t s,FreeRoute.g K f c s,FreeRoute.b K f c s⟩
theorem actualBack {K f S c k a b p q m D} (C:State K f S c k a b p q m D) (R:ProfileRoute K f c) (F:FreeRoute K f c R)
    (lim:m≤1) (col:∀y∈core K.A K.B (!c),degree (core K.A K.B c) y≤3)
    (row:∀x∈core K.A K.B c,degree (core K.A K.B (!c)) x≤3)
    {kind th} (check:run k (a-k) D m kind th p k D.z D.x (k-D.y) (a-k-D.w) 0=true):
    goal kind th (∑s∈pureSigns K f c,metric kind (pureBack F s)):=by
  classical
  let P:=pureSigns K f c;let M:=mixed K f c
  have five:Allowed K f c 5:=fun i im=>⟨by omega,fun _=>mixedFive K im⟩
  obtain ⟨vp,vm,_⟩:=Three.validSmall K C.owns C.prefers R F col row five
  rw [C.shared,C.leftSize,C.allocation] at vp
  rw [C.shared,C.allocation] at vm
  obtain ⟨L,length,fromP,sumP⟩:=listSums P (pureBack F)
  obtain ⟨item,valid,sumM⟩:=oneItem M (mixItem R F) (Three.Valid k 0 D) (Three.zeroValid ..)
    (fun i im=>(vm i im).1) (C.mixedSize.le.trans lim)
  let l:=ofItem item
  have zero (no:m=0):l.t=0:=by
    have h:=sumM Item.t rfl
    have nil:M=∅:=Finset.card_eq_zero.mp (C.mixedSize.trans no)
    rw [nil,Finset.sum_empty] at h;exact h.symm
  have freeParts (g:OperandId 20→Nat):(∑i∈freeFor K f c,g i)=(∑i∈P,g i)+∑i∈M,g i:=by
    have t:=Finset.sum_sdiff (f:=g) (pureSubsetFree (K:=K) (f:=f) (c:=c));exact t.symm.trans (Nat.add_comm _ _)
  have tc:=F.count C.owns;rw [freeParts,C.shared] at tc
  have totals:=F.totals C.owns C.prefers
  have ze:=totals.1;rw [freeParts] at ze
  change _≤(actual K f c).z at ze;rw [C.allocation] at ze
  have xe:(∑i∈P,F.t i*FreeRoute.b K f c i)≤D.x:=(Finset.sum_le_sum_of_subset pureSubsetFree).trans (totals.2.trans_eq (congrArg Caps.x C.allocation))
  obtain ⟨gs,bs⟩:=FreeRoute.pureCover K C.owns C.prefers c
  change (paired f).card≤_+(actual K f c).y at gs
  change (fringe K f c).card≤_+(actual K f c).w at bs
  rw [C.shared,C.allocation] at gs
  rw [C.allocation] at bs
  have fc:(fringe K f c).card=a-k:=by unfold fringe;rw [Finset.card_sdiff_of_subset (taggedInCore C.owns C.prefers c),taggedCount C.owns,C.leftSize,C.shared]
  rw [fc] at bs
  have tM:=sumM Item.t rfl;have eM:=sumM (fun i=>ce i.t i.g) rfl
  have len:L.length=p:=length.trans C.pure
  rw [←len] at check
  have ret:=sound L l (fun v mem=>by obtain ⟨i,im,rfl⟩:=fromP v mem;exact locOf (vp i im))
    (locOf valid) zero check
    (by rw [sumP BRow.t];change (∑i∈P,F.t i)+item.t=k;rw [←tM];exact tc)
    (by rw [sumP ez];change (∑i∈P,ce (F.t i) (FreeRoute.g K f c i))+ce item.t item.g≤_;rw [←eM];exact ze)
    (by rw [sumP xx];exact xe)
    (by rw [sumP BRow.g];exact Nat.sub_le_iff_le_add.mpr gs)
    (by rw [sumP BRow.b];exact Nat.sub_le_iff_le_add.mpr bs)
  rwa [Nat.zero_add,sumP] at ret
end Cached8101.Cross.BlockBudget.Bare16
#print axioms Cached8101.Cross.BlockBudget.Bare16.actualBack
