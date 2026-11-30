import PEqualNP.Research.L_meta_8101.L_meta_8101_P9GridCapacity
import PEqualNP.Research.L_meta_8101.L_meta_8101_TagBackupDestinations
namespace Cached8101.Cross
attribute [local irreducible] near vertices
set_option maxHeartbeats 850000

def alternatives (K : Candidate) (p q : V) (s t : OperandId 20) :=
  (positions K.A K.B p).erase s ∪ (positions K.A K.B q).erase t

theorem alternativeWidth (K : Candidate) {p q : V} {s t : OperandId 20}
    (ps : p∈vertices K.A K.B s) (qt : q∈vertices K.A K.B t) : (alternatives K p q s t).card≤6 := by
  have a:=Finset.card_erase_add_one (mem_positions.mpr ps)
  have b:=Finset.card_erase_add_one (mem_positions.mpr qt)
  have c:=positions_card K.disjoint K.width p; have d:=positions_card K.disjoint K.width q
  have h:=Finset.card_union_le ((positions K.A K.B p).erase s) ((positions K.A K.B q).erase t)
  unfold alternatives; omega

/-- Every one of sixteen minimal double-pencil covers needs an alternative to two opposed literals. -/
theorem gridDemand (K : Candidate) {p q : V} {s t : OperandId 20} (pq : p≠q)
    (col : color p=color q) (index : s.1=t.1) (diff : s≠t) :
    pencilGrid p q ⊆ (alternatives K p q s t).biUnion (fun j => fitsPencils p q (sector K (color p) j)) := by
  classical
  intro z zg
  let T:Finset V:={z.1,z.2}
  have opposite {x y : V} (h : y∈near x) : color y=(!color x):=boolOpposite (colorsDiffer (near_mem.mp h))
  have z1:=opposite (Finset.mem_sdiff.mp (Finset.mem_product.mp zg).1).1
  have z2:=opposite (Finset.mem_sdiff.mp (Finset.mem_product.mp zg).2).1
  have sub : T⊆sameColor (!color p):=Finset.insert_subset_iff.mpr
    ⟨mem_sameColor.mpr z1,Finset.singleton_subset_iff.mpr (mem_sameColor.mpr (z2.trans (congrArg Bool.not col.symm)))⟩
  have few : T.card≤4:=by have h:=Finset.card_insert_le z.1 {z.2}; simp only [Finset.card_singleton] at h; change ({z.1,z.2}:Finset V).card≤4; omega
  let C:=avoidCover (!color p) T
  have onto {v} (vc : color v=color p) : v∈C ↔ v∈region z := by
    have neq : color v≠(!color p):=fun eq => negFlip (color p) (eq.symm.trans vc)
    rw [show C=avoidCover (!color p) T from rfl,avoid_other neq]
    simp only [T,Finset.mem_insert,Finset.mem_singleton,region,Finset.mem_union,near_mem]
    constructor
    · rintro ⟨u,rfl|rfl,h⟩ <;> first | exact Or.inl h | exact Or.inr h
    · rintro (h|h)
      · exact ⟨z.1,Or.inl rfl,h⟩
      · exact ⟨z.2,Or.inr rfl,h⟩
  have mc:=avoid_minimal sub few
  obtain ⟨X,Y,dis,cover⟩:=K.covers C mc.1 mc.2
  have trace (v) : Hits (chosen X Y) (positions K.A K.B v) ↔ v∈C:=by rw [chosen_hits,cover]
  have inc:=endsIn zg
  obtain ⟨i,ip,selI⟩:=(trace p).mpr ((onto rfl).mpr (Finset.mem_union_left _ inc.1))
  obtain ⟨j,jq,selJ⟩:=(trace q).mpr ((onto col.symm).mpr (Finset.mem_union_right _ inc.2))
  have fits {l} (sel : l∈chosen X Y) : z∈fitsPencils p q (sector K (color p) l) := by
    apply Finset.mem_filter.mpr; refine ⟨zg,?_⟩
    intro v vm
    obtain ⟨vl,vc⟩:=Finset.mem_inter.mp vm
    exact (onto (mem_sameColor.mp vc)).mp ((trace v).mp ⟨l,mem_positions.mpr vl,sel⟩)
  by_cases si : i=s
  · have jt : j≠t:=fun eq => diff (si ▸ eq ▸ chosen_compatible dis i selI j selJ (si ▸ eq ▸ index))
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨jt,jq⟩),fits selJ⟩
  · exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨si,ip⟩),fits selI⟩

theorem coordinateCost (K : Candidate) {p q : V} {s t : OperandId 20} (pq : p≠q)
    (col : color p=color q) (index : s.1=t.1) (diff : s≠t) :
    16≤∑j∈alternatives K p q s t,pencilCapacity (sector K (color p) j).card := by
  have h:=(Finset.card_le_card (gridDemand K pq col index diff)).trans Finset.card_biUnion_le
  rw [gridSize pq col] at h
  exact h.trans (Finset.sum_le_sum (fun j _ => gridCapacity pq col _))

theorem shoreCollision (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v)) (c) :
    ∃p∈sameColor c,∃q∈sameColor c,p≠q ∧ (f p).1=(f q).1 ∧
    16≤∑j∈alternatives K p q (f p) (f q),pencilCapacity (sector K c j).card := by
  classical
  let X:=sameColor c
  let g (v : X):=(f v.val).1
  have no : ¬Function.Injective g:=by
    intro inj
    have lim:=Fintype.card_le_of_injective g inj
    simp only [Fintype.card_coe,Fintype.card_fin] at lim
    change (sameColor c).card≤20 at lim
    rw [(by decide : ∀c,(sameColor c).card=21) c] at lim
    omega
  unfold Function.Injective at no; push Not at no
  obtain ⟨p,q,idx,ne⟩:=no
  have pq : p.val≠q.val:=fun h => ne (Subtype.ext h)
  have pc:=mem_sameColor.mp p.property; have qc:=mem_sameColor.mp q.property
  have co:=pc.trans qc.symm
  have df : f p.val≠f q.val:=fun h => pq (sameOwnerInjective ho co h)
  exact ⟨p.val,p.property,q.val,q.property,pq,idx,by simpa only [pc] using coordinateCost K pq co idx df⟩
end Cached8101.Cross
#print axioms Cached8101.Cross.shoreCollision
