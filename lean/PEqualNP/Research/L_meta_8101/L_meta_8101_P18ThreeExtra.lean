import PEqualNP.Research.L_meta_8101.L_meta_8101_P18SparePencil
namespace Cached8101.Cross.BlockBudget.Fringe18
open SixCore (core coreMem taggedInCore)
open ProfileRoute (h v)
open FreeRoute (G)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 1450000
theorem bareEq {K f c} (nil:mixed K f c=∅):freeFor K f c=pureSigns K f c:=by
  apply Finset.Subset.antisymm _ pureSubsetFree
  intro u um;by_contra no
  have bad:u∈mixed K f c:=Finset.mem_sdiff.mpr ⟨um,no⟩
  rw [nil] at bad;exact Finset.notMem_empty _ bad

/-- At most two primary fringe incidences force at least three clients onto opposite fringe owners. -/
theorem extraClients {K f c i j} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (R:ProfileRoute K f c) (k:(paired f).card=6) (fr:3≤(fringe K f c).card)
    (ij:i≠j) (pair:pureSigns K f c={i,j}) (nil:mixed K f c=∅) (few:(actual K f c).x≤2):
    3≤∑s∈unpairedCoreSigns K f c,R.n s:=by
  classical
  let N:=R.n;let H:=h K f c;let Vv:=v K f c;let X:=unpairedCoreSigns K f c
  have sumAll (g:OperandId 20→Nat):(∑s∈labelsAll K f c,g s)=g i+g j+∑s∈X,g s:=by
    rw [sumParts K f c,pair,nil,Finset.sum_pair ij,Finset.sum_empty,Nat.add_zero]
  have total:=R.toPacking.groupSum;rw [sumAll,taggedCount ho,k] at total
  change N i+N j+(∑s∈X,N s)=6 at total
  have spent:=R.totalCharges.2;rw [sumAll] at spent
  change N i*Vv i+N j*Vv j+_≤(actual K f c).x at spent
  have cap:N i*Vv i+N j*Vv j≤2:=(Nat.le_add_right _ _).trans (spent.trans few)
  have pcover:=(pureNeeds K ho pref c).2;rw [pair,Finset.sum_pair ij] at pcover
  change (fringe K f c).card≤Vv i+Vv j at pcover
  have ni:N i≤3:=(R.holdBounds ho pref (fun p _=>maxDegree _ p) i).2.1
  have nj:N j≤3:=(R.holdBounds ho pref (fun p _=>maxDegree _ p) j).2.1
  by_contra! low
  change (∑s∈X,N s)<3 at low
  have ip:1≤N i:=by omega
  have jp:1≤N j:=by omega
  have first:=Nat.mul_le_mul_right (Vv i) ip;have second:=Nat.mul_le_mul_right (Vv j) jp
  rw [Nat.one_mul] at first second;omega

theorem fixedPencil {K f c s} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (many:2≤FreeRoute.g K f c s) (more:FreeRoute.g K f c s<F.t s):
    ∃y:V,∀w,G K f c s⊆near w → w=y:=by
  classical
  obtain ⟨p,pm,out⟩:=Finset.not_subset.mp (show ¬F.group s⊆G K f c s from fun sub=>Nat.not_le_of_gt more (Finset.card_le_card sub))
  let y:=R.toPacking.mate p
  have center:G K f c s⊆near y:=fun q qm=>F.forces ho pref pm (Finset.mem_union_left _ qm) (fun e=>out (e ▸ qm))
  refine ⟨y,fun w incl=>?_⟩
  by_contra ne
  have one:FreeRoute.g K f c s≤1:=(Finset.card_le_card (Finset.subset_inter incl center)).trans (commonSmall w y ne)
  omega

theorem heldClients {K f c} (R:ProfileRoute K f c) {T:Finset V}
    (cap:∀s∈unpairedCoreSigns K f c,tagHeld K f c s⊆T):
    (∑s∈unpairedCoreSigns K f c,R.n s)≤T.card:=by
  classical
  let X:=unpairedCoreSigns K f c;let group:=R.toPacking.group
  have dis:(X:Set (OperandId 20)).PairwiseDisjoint group:=by
    intro i _ j _ ne;apply Finset.disjoint_left.mpr;intro p pi pj
    exact ne ((Finset.mem_filter.mp pi).2.symm.trans (Finset.mem_filter.mp pj).2)
  have sub:X.biUnion group⊆T:=by
    intro p pm;obtain ⟨s,sm,pg⟩:=Finset.mem_biUnion.mp pm;exact cap s sm (R.groupInHeld s pg)
  have bound:=Finset.card_le_card sub;rwa [Finset.card_biUnion dis] at bound

theorem twoCenters {K f c i j} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    {R:ProfileRoute K f c} (F:FreeRoute K f c R) (two:freeFor K f c={i,j})
    (left:back F i=⟨3,2,0⟩) (right:back F j=⟨3,2,0⟩) (Q:ProfileRoute K f (!c)):
    (∑s∈unpairedCoreSigns K f (!c),Q.n s)≤2:=by
  classical
  have point (s) (form:back F s=⟨3,2,0⟩):∃y:V,∀w,G K f c s⊆near w → w=y:=by
    have t:F.t s=3:=congrArg Bare16.BRow.t form;have g:FreeRoute.g K f c s=2:=congrArg Bare16.BRow.g form
    exact fixedPencil F ho pref (by omega) (by omega)
  obtain ⟨v,vi⟩:=point i left;obtain ⟨w,wj⟩:=point j right
  have sub (s) (sm:s∈unpairedCoreSigns K f (!c)):tagHeld K f (!c) s⊆({v,w}:Finset V):=by
    intro y ym;obtain ⟨p,pm,eq⟩:=Finset.mem_image.mp sm
    have pu:p∈fringe K f c:=by simpa only [fringe,Bool.not_not] using pm
    obtain ⟨yt,yh⟩:=Finset.mem_inter.mp ym
    have yc:=mem_sameColor.mp (Finset.mem_filter.mp yt).1
    obtain ⟨t,free,_,_,pencil⟩:=witness K ho pref pu (eq ▸ yh) (fun e=>negFlip c (yc.symm.trans e))
    have inc:=tagSubset pu pencil
    rw [two] at free;rcases Finset.mem_insert.mp free with ti|tj
    · rw [ti] at inc;exact Finset.mem_insert.mpr (.inl (vi y inc))
    · rw [Finset.mem_singleton.mp tj] at inc;exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (wj y inc)))
  exact (heldClients Q sub).trans (Finset.card_le_two)
end Cached8101.Cross.BlockBudget.Fringe18
#print axioms Cached8101.Cross.BlockBudget.Fringe18.extraClients
