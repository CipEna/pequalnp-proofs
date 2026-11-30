import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Ledger
import PEqualNP.Research.L_meta_8101.L_meta_8101_P19AlignedCharge
namespace Cached8101.Cross.BlockBudget.Front21
open SixCore (core taggedInCore coreMem)
open ProfileRoute (h v)
open Restricted (omissions)
attribute [local irreducible] core vertices near pureSigns
set_option maxHeartbeats 2200000
def sideKind (rev:Bool) (x y:Nat):Fin 5:=
  if rev then (if x=0 then 3 else if y=0 then 2 else 4)
  else (if y=0 then 2 else if x=0 then 3 else 4)
theorem kindFacts (rev x y):
    sideKind rev x y≠0 ∧ sideKind rev x y≠1 ∧ (sideKind rev x y=3 → x=0) ∧
      (sideKind rev x y=4 → 0<x ∧ 0<y):=by
  cases rev <;> by_cases u:x=0 <;> by_cases v:y=0 <;> simp_all [sideKind] <;> omega
noncomputable def paramsOf (K:Candidate) (f:V→OperandId 20) (c rev:Bool) (d r e:Nat):Params:=
  let t:=countTypes K f (if rev then !c else c)
  ⟨(core K.A K.B c).card,(core K.A K.B (!c)).card,(paired f).card,(pureSigns K f c).card,
    if rev then t.r else t.l,if rev then t.l else t.r,t.b,d,r,e,actual K f c⟩
noncomputable def omF (K:Candidate) (f:V→OperandId 20) (c:Bool) (s:OperandId 20):Nat:=(fringe K f c∩omissions K c s).card
noncomputable def point {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R) (j:Fin 5) (s:OperandId 20):Atom:=
  ⟨j,R.n s,h K f c s,v K f c s,if j=1 then 0 else F.t s,if j=1 then 0 else FreeRoute.g K f c s,
    if j=1 then 0 else FreeRoute.b K f c s,
    if j=0 then (paired f).card-h K f c s else tagMarkers K f c s,
    if j=0 then (fringe K f c).card-v K f c s else omF K f c s⟩
noncomputable def deck {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R) (rev:Bool):Ledger:=
  ⟨pureSigns K f c,unpairedCoreSigns K f c,mixed K f c,point F 0,point F 1,
    fun s=>point F (sideKind rev (h K f c s) (h K f (!c) s)) s⟩
theorem omissionParts {K f c} (ho:∀x,Owns K.A K.B x (f x)) (pref:PrefersSingles K.A K.B f) (s):
    tagMarkers K f c s+omF K f c s=(omissions K c s).card ∧
    tagMarkers K f c s≤(paired f).card-h K f c s ∧ omF K f c s≤(fringe K f c).card-v K f c s:=by
  classical
  let T:=tagged f c;let U:=fringe K f c;let O:=omissions K c s
  have sub:O⊆core K.A K.B c:=Finset.filter_subset _ _
  have split:(T∩O)∪(U∩O)=O:=by ext p;simp [T,U,O,fringe];grind
  have ds:Disjoint (T∩O) (U∩O):=Finset.disjoint_left.mpr fun _ a b=>(Finset.mem_sdiff.mp (Finset.mem_inter.mp b).1).2 (Finset.mem_inter.mp a).1
  have td:=disjointMarkers (f:=f) (c:=c) (s:=s) ho
  have dis:Disjoint (fringeHeld K f c s) (U∩O):=Finset.disjoint_left.mpr
    fun _ hold miss=>Restricted.omissionAbsent (Finset.mem_inter.mp miss).2 (Finset.mem_inter.mp hold).2
  have ub:=Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left :
      fringeHeld K f c s∪(U∩O)⊆U)
  rw [Finset.card_union_of_disjoint dis] at ub
  exact ⟨(Finset.card_union_of_disjoint ds).symm.trans (congrArg Finset.card split),by omega,by change _≤U.card-(fringeHeld K f c s).card; change (U∩O).card≤_;omega⟩
theorem extraSize {K f c} (ho:∀x,Owns K.A K.B x (f x)) (pref:PrefersSingles K.A K.B f):
    (unpairedCoreSigns K f c).card=(core K.A K.B (!c)).card-(paired f).card:=by
  let U:=fringe K f (!c);have col (q) (qm:q∈U):color q=(!c):=(coreMem.mp (Finset.mem_sdiff.mp qm).1).1
  have inj:Set.InjOn f ↑U:=fun p pm q qm eq=>sameOwnerInjective ho ((col _ pm).trans (col _ qm).symm) eq
  change (U.image f).card=_
  rw [Finset.card_image_of_injOn inj];exact Fringe18.fringeCount ho pref _
theorem actualLocal {K f c S d r e} (rev:Bool) (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (agree:Aligned19.Agrees R F)
    (col:∀u∈core K.A K.B (!c),degree (core K.A K.B c) u≤d)
    (row:∀u∈core K.A K.B c,degree (core K.A K.B (!c)) u≤r):
    (deck F rev).All (Local (paramsOf K f c rev d r e)):=by
  classical
  let k:=(paired f).card;let P:=pureSigns K f c;let X:=unpairedCoreSigns K f c;let M:=mixed K f c
  let D:=actual K f c;let U:=fringe K f c
  have dc:=Fringe18.fringeCount ho pref c
  have valid:=validRows K ho pref R F col row (C:=D) ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
  have common (s) (mem:s∈labelsAll K f c): h K f c s≤k ∧ v K f c s≤U.card ∧ R.n s≤3 ∧ R.n s≤h K f c s ∧
      primary D d (R.n s) (h K f c s) (v K f c s):=
    ⟨(Finset.card_le_card Finset.inter_subset_left).trans_eq (taggedCount ho c),Finset.card_le_card Finset.inter_subset_left,
      R.toPacking.groupCapThree s,(R.holdBounds ho pref col s).1,valid.1 s mem⟩
  have free (s) (sf:s∈freeFor K f c):F.t s≤h K f c s ∧ FreeRoute.g K f c s≤h K f c s ∧
      FreeRoute.b K f c s≤v K f c s ∧ clear D d r (h K f c s) (v K f c s) (F.t s) (FreeRoute.g K f c s) (FreeRoute.b K f c s):=
    ⟨Finset.card_le_card (F.inHeld s),(FreeRoute.clearBounds K f c s).1,(FreeRoute.clearBounds K f c s).2.1,valid.2 s sf⟩
  have pu (s) (sp:s∈P):=common s (Finset.mem_union_left _ (pureSubsetFree sp))
  have ex (s) (sx:s∈X):=common s (Finset.mem_union_right _ sx)
  have mi (s) (sm:s∈M):=common s (Finset.mem_union_left _ (Finset.mem_sdiff.mp sm).1)
  refine ⟨?_,?_,?_⟩
  · intro s sp;obtain ⟨h1,h2,h3,h4,h5⟩:=pu s sp;obtain ⟨t1,t2,t3,t4⟩:=free s (pureSubsetFree sp)
    have sub:=Finset.card_le_card (Aligned19.primarySubset agree sp)
    have unique (sz:P.card=1):h K f c s=k ∧ v K f c s=U.card:=by
      obtain ⟨j,pj⟩:=Finset.card_eq_one.mp sz
      have eq:s=j:=Finset.mem_singleton.mp (pj ▸ sp);subst j
      obtain ⟨hp,fr⟩:=pureNeeds K ho pref c;change _≤∑i∈P,_ at hp fr
      rw [pj,Finset.sum_singleton,taggedCount ho] at hp;rw [pj,Finset.sum_singleton] at fr
      exact ⟨Nat.le_antisymm h1 hp,Nat.le_antisymm h2 fr⟩
    change Local _ (point F 0 s)
    simp [Local,point,paramsOf,Params.u,Atom.extra,Atom.pure,←dc]
    exact ⟨h1,h2,h3,h4,h5,t1,t2,t3,t4,sub,unique⟩
  · intro s sx;obtain ⟨h1,h2,h3,h4,h5⟩:=ex s sx
    have ⟨part,ot,ofr⟩:=omissionParts (c:=c) ho pref s
    have cap:=ownerOmitPoint K ho c col sx
    have tm:tagMarkers K f c s≤D.y:=(Finset.single_le_sum (fun _ _=>Nat.zero_le _) sx).trans (markerSum K ho c)
    have fm:omF K f c s≤D.w:=(Finset.single_le_sum (fun _ _=>Nat.zero_le _) sx).trans (Prices19.fringeOmissions ho)
    change Local _ (point F 1 s)
    simp [Local,point,paramsOf,Params.u,Atom.extra,Atom.pure,←dc]
    exact ⟨h1,h2,h3,h4,h5,ot,ofr,part.trans_le cap,tm,fm⟩
  · intro s sm
    let j:=sideKind rev (h K f c s) (h K f (!c) s)
    obtain ⟨j0,j1,j3,j4⟩:=kindFacts rev (h K f c s) (h K f (!c) s)
    change j≠0 at j0;change j≠1 at j1
    obtain ⟨h1,h2,h3,h4,h5⟩:=mi s sm
    obtain ⟨t1,t2,t3,t4⟩:=free s (Finset.mem_sdiff.mp sm).1
    obtain ⟨part,ot,ofr⟩:=omissionParts (c:=c) ho pref s
    have cap:tagMarkers K f c s+omF K f c s≤(if j=4 then 1 else 5):=by
      split
      · rename_i eq;exact part.trans_le (mixedOtherCap K ho pref tight sm (j4 eq).2)
      · exact part.trans_le (mixedFive K sm)
    change Local _ (point F j s)
    simp [Local,point,paramsOf,Params.u,Atom.extra,Atom.pure,j0,j1,←dc]
    exact ⟨h1,h2,h3,h4,h5,t1,t2,t3,t4,(fun nh=>Finset.card_eq_zero.mp (j3 nh)),fun eq=>Finset.card_pos.mp (j4 eq).1,ot,ofr,cap⟩
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.actualLocal
