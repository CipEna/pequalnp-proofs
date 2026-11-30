import PEqualNP.Research.L_meta_8101.L_meta_8101_P11HistogramBound
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20CrossSizePencils
namespace Cached8101.Cross.BlockBudget.Front21
open SixCore (core taggedInCore coreMem)
open ProfileRoute (h v)
open Restricted (omissions omissionPencil)
attribute [local irreducible] core vertices near pureSigns
set_option maxHeartbeats 2800000

/-- A fringe owner's omissions and a tagged client's primary charge are paid by disjoint
opposite vertices. The same threshold can therefore price the two uses jointly. -/
theorem primaryOwnerTail {K f c} (R:ProfileRoute K f c) (ho:∀w,Owns K.A K.B w (f w))
    (pref:PrefersSingles K.A K.B f) (i:Nat):
    (∑s∈labelsAll K f c,R.n s*((h K f c s-1+v K f c s)-i))+
      (∑s∈unpairedCoreSigns K f c,((omissions K c s).card-i))≤
        excess (core K.A K.B c) (core K.A K.B (!c)) i:=by
  classical
  let A:=core K.A K.B c
  let T:=tagged f c
  let M:=tagged f (!c)
  let Y:=fringe K f (!c)
  let cost (q:V):=degree A q-i
  have one (s) (p) (pg:p∈R.toPacking.group s):
      ((h K f c s-1+v K f c s)-i)≤cost (R.toPacking.mate p):=by
    have split:=splitShore (taggedInCore ho pref c) ({R.toPacking.mate p}:Finset V)
    simp only [edges,Finset.sum_singleton] at split
    have amt:=R.perTag pg
    change degree (fringe K f c) _+degree (tagged f c) _=degree A _ at split
    dsimp [cost];omega
  have each (s) (_:s∈labelsAll K f c):
      R.n s*((h K f c s-1+v K f c s)-i)≤∑p∈R.toPacking.group s,cost (R.toPacking.mate p):=by
    simpa only [Finset.sum_const,smul_eq_mul] using Finset.sum_le_sum (one s)
  have sum:=Finset.sum_le_sum each
  have map:(T:Set V).MapsTo R.toPacking.label ↑(labelsAll K f c):=fun p pt=>R.toPacking.labels p pt
  unfold Packing.group at sum
  rw [Finset.sum_fiberwise_of_maps_to map] at sum
  have dst:(∑p∈T,cost (R.toPacking.mate p))≤∑q∈M,cost q:=by
    rw [←Finset.sum_image R.toPacking.unique]
    exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr R.toPacking.mates)
  have col (q) (qm:q∈Y):color q=(!c):=(coreMem.mp (Finset.mem_sdiff.mp qm).1).1
  have inj:Set.InjOn f ↑Y:=fun q qm z zm eq=>sameOwnerInjective ho ((col _ qm).trans (col _ zm).symm) eq
  have ext:(∑s∈unpairedCoreSigns K f c,((omissions K c s).card-i))≤∑q∈Y,cost q:=by
    change (∑s∈Y.image f,_)≤_
    rw [Finset.sum_image inj];apply Finset.sum_le_sum;intro q qm
    have om:omissions K c (f q)⊆A:=Finset.filter_subset _ _
    have cap: (omissions K c (f q)).card≤degree A q:=
      (Finset.card_le_card (Finset.subset_inter (omissionPencil (col _ qm) (ho q).1) om)).trans (intersections _ _).le
    exact Nat.sub_le_sub_right cap _
  have part:=Finset.sum_sdiff (f:=cost) (taggedInCore ho pref (!c))
  change (∑q∈Y,cost q)+(∑q∈M,cost q)=_ at part
  change _≤∑q∈core K.A K.B (!c),cost q
  exact (Nat.add_le_add (sum.trans dst) ext).trans_eq ((Nat.add_comm ..).trans part)

theorem excessDegree {A B:Finset V} {q} (mem:q∈B) (i:Nat):degree A q-i≤excess A B i:=
  Finset.single_le_sum (f:=fun q=>degree A q-i) (fun _ _=>Nat.zero_le _) mem

theorem elevenTails {A B:Finset V} {c} (ap:A⊆sameColor c) (bp:B⊆sameColor (!c))
    (a:A.card=9) (b:B.card=11) (e:edges A B=16):excess A B 2≤1 ∧ excess B A 2≤2:=by
  constructor
  · apply Density.tailBound ap bp;rw [a,b,e];decide +kernel
  · apply Density.tailBound bp (by simpa only [Bool.not_not] using ap)
    rw [b,a,symmetric B A,e];decide +kernel
theorem caps {A B:Finset V} {c} (ap:A⊆sameColor c) (bp:B⊆sameColor (!c))
    {a b} (al:A.card=a) (bl:B.card=b) (e:edges A B=16)
    (sh:(a=9 ∧ b=11) ∨ (a=9 ∧ b=10) ∨ (a=10 ∧ b=10)):
    (∀q∈B,degree A q≤(if b=11 then 3 else 4)) ∧
    (∀q∈A,degree B q≤(if a=9 ∧ b=10 then 5 else 4)):=by
  rcases sh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨l,r⟩:=elevenTails ap bp al bl e
    exact ⟨fun q qm=>by have h:=excessDegree (A:=A) qm 2;change degree A q≤3;omega,
      fun q qm=>by have h:=excessDegree (A:=B) qm 2;change degree B q≤4;omega⟩
  all_goals
    constructor
    · intro q qm;have h:=selectedDegree ap bp qm;rw [al,bl,e] at h
      exact (by decide : ∀j:Fin 6,admissibleDegree _ _ 16 j.val=true → j.val≤4)
        ⟨_,Nat.lt_succ_of_le (maxDegree _ _)⟩ h
    · intro q qm;have h:=selectedDegree bp (by simpa only [Bool.not_not] using ap) qm
      rw [bl,al,symmetric B A,e] at h
      first
      | exact maxDegree _ _
      | exact (by decide : ∀j:Fin 6,admissibleDegree 10 10 16 j.val=true → j.val≤4) ⟨_,Nat.lt_succ_of_le (maxDegree _ _)⟩ h
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.primaryOwnerTail
#print axioms Cached8101.Cross.BlockBudget.Front21.caps
