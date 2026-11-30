import PEqualNP.Research.L_meta_8101.L_meta_8101_P21CollectiveHolders
namespace Cached8101.Cross.BlockBudget.Front21
open SixCore (core coreMem taggedInCore)
open ProfileRoute (h v)
open FreeRoute (G g B b)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1600000
noncomputable def centers (K:Candidate) (f:V→OperandId 20) (c:Bool) (s:OperandId 20) (q:V):Finset V:=
  (G K f c s ∪ B K f c s).erase q
theorem centerCore {K f c s q z} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f) (h:z∈centers K f c s q):z∈core K.A K.B c:=by
  rcases Finset.mem_union.mp (Finset.mem_erase.mp h).2 with tag|fr
  · exact taggedInCore ho pref c (FreeRoute.taggedClearMem tag)
  · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp fr).1).1).1
theorem centerFloor (K:Candidate) (f:V→OperandId 20) (c:Bool) (s:OperandId 20) {q} (qm:q∈fringe K f c):
    g K f c s+(b K f c s-1)≤(centers K f c s q).card:=by
  classical
  let A:=G K f c s;let D:=B K f c s
  have dis:Disjoint A D:=Finset.disjoint_left.mpr fun z za zd=>
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp zd).1).1).2 (FreeRoute.taggedClearMem za)
  have miss:q∉A:=fun h=>(Finset.mem_sdiff.mp qm).2 (FreeRoute.taggedClearMem h)
  have eq:centers K f c s q=A∪D.erase q:=by
    ext z;by_cases h:z=q
    · subst z;simp [centers,A,D,show q∉G K f c s from miss]
    · simp [centers,A,D,h]
  rw [eq,Finset.card_union_of_disjoint (dis.mono_right (Finset.erase_subset q D))]
  change A.card+(D.card-1)≤A.card+(D.erase q).card
  by_cases h:q∈D
  · have:=Finset.card_erase_add_one h;omega
  · rw [Finset.erase_eq_of_notMem h];omega
def visibleCap (a r t g b v other:Nat):Nat:=
  if v=0 ∨ 0<other ∨ (2≤t ∧ 3≤g) then 0 else
  if 2≤g+(b-1) then 1 else if 0<g+(b-1) then r else a
noncomputable def visibleSlots {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R) (r:Nat) (s:OperandId 20):Nat:=
  visibleCap (core K.A K.B (!c)).card r (F.t s) (g K f c s) (b K f c s) (v K f c s) (v K f (!c) s)
theorem visibleOwner {K f c q r} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (row:∀z∈core K.A K.B c,degree (core K.A K.B (!c)) z≤r) (qu:q∈fringe K f c):
    (core K.A K.B (!c)∩vertices K.A K.B (f q)).card≤
      ∑s∈freeFor K f c,if q∈vertices K.A K.B s then visibleSlots F r s else 0:=by
  classical
  let Y:=core K.A K.B (!c)∩vertices K.A K.B (f q)
  let C (s:OperandId 20):Finset V:=Y.filter fun y=>q∈vertices K.A K.B s ∧
    Disjoint (vertices K.A K.B s) (fringe K f (!c)) ∧ centers K f c s q⊆near y
  have sub:Y⊆(freeFor K f c).biUnion C:=by
    intro y ym
    obtain ⟨yt,yh⟩:=Finset.mem_inter.mp ym
    have col:=(coreMem.mp yt).1
    obtain ⟨s,free,held,ds,line⟩:=Fringe18.witness K ho pref qu yh (fun z=>negFlip c (col.symm.trans z))
    exact Finset.mem_biUnion.mpr ⟨s,free,Finset.mem_filter.mpr
      ⟨ym,held,ds.mono_right (Finset.subset_insert _ _),line⟩⟩
  apply (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
  apply Finset.sum_le_sum;intro s _
  by_cases empty:C s=∅
  · rw [empty,Finset.card_empty];exact Nat.zero_le _
  obtain ⟨y,ym⟩:=Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨_,hold,other,line⟩:=Finset.mem_filter.mp ym
  have pos:0<v K f c s:=Finset.card_pos.mpr ⟨q,Finset.mem_inter.mpr ⟨qu,hold⟩⟩
  have zero:v K f (!c) s=0:=by
    apply Finset.card_eq_zero.mpr
    exact Finset.disjoint_iff_inter_eq_empty.mp other.symm
  have weak:¬(2≤F.t s ∧ 3≤g K f c s):=by
    rintro ⟨a,b⟩;have h:=Fringe18.pencilLimit F ho pref a (Fringe18.tagSubset qu line);omega
  have enough:=centerFloor K f c s qu
  rw [if_pos hold]
  simp only [visibleSlots,visibleCap,zero,Nat.not_lt_zero,or_false,Nat.ne_of_gt pos,false_or,weak,ite_false]
  split
  · rename_i two
    by_contra! big
    obtain ⟨u,um,v',vm,ne⟩:=Finset.one_lt_card.mp big
    have cap: (centers K f c s q).card≤1:=(Finset.card_le_card (Finset.subset_inter (Finset.mem_filter.mp um).2.2.2
      (Finset.mem_filter.mp vm).2.2.2)).trans (commonSmall _ _ ne)
    omega
  · split
    · rename_i some
      obtain ⟨z,zg⟩:=Finset.card_pos.mp (show 0<(centers K f c s q).card by omega)
      have zt:=centerCore ho pref zg
      have subset:C s⊆(core K.A K.B (!c)).filter (fun y=>y∈near z):=by
        intro j jm
        exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp jm).1).1,
          near_mem.mpr (near_mem.mp ((Finset.mem_filter.mp jm).2.2.2 zg)).symm⟩
      exact (Finset.card_le_card subset).trans (row _ zt)
    · exact (Finset.card_le_card (Finset.filter_subset ..)).trans (Finset.card_le_card Finset.inter_subset_left)

/-- Count all opposite core holders collectively. Only fringe owners actually holding
the backup sign can spend its capacity; a clear center limits the price by its degree. -/
theorem visibleHolders {K f c r} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (row:∀z∈core K.A K.B c,degree (core K.A K.B (!c)) z≤r):
    (∑s∈unpairedCoreSigns K f (!c),(core K.A K.B (!c)∩vertices K.A K.B s).card)≤
      ∑s∈freeFor K f c,v K f c s * visibleSlots F r s:=by
  classical
  let U:=fringe K f c
  have col (u) (um:u∈U):color u=c:=(coreMem.mp (Finset.mem_sdiff.mp um).1).1
  have inj:Set.InjOn f ↑U:=fun p pm q qm eq=>sameOwnerInjective ho ((col _ pm).trans (col _ qm).symm) eq
  have extra:unpairedCoreSigns K f (!c)=U.image f:=by simp [unpairedCoreSigns,U,fringe]
  rw [extra,Finset.sum_image inj]
  have all:=Finset.sum_le_sum (s:=U) (fun q qm=>visibleOwner F ho pref row qm)
  apply all.trans
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum;intro s _
  have eq:U.filter (fun q=>q∈vertices K.A K.B s)=fringeHeld K f c s:=by ext q;simp [U,fringeHeld]
  rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,eq]
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.visibleHolders
