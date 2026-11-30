import PEqualNP.Research.L_meta_8101.L_meta_8101_P7MarkerBudget
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices pureSigns unusedSigns
set_option maxHeartbeats 650000

/-- The backup lemma already implies the individual contained-sign condition,
even for covers which have redundant vertices. -/
theorem localContained (K : Candidate) {C : Finset V} (cov : Covers C) {p : V} (pm : p∈C) :
    ∃s∈positions K.A K.B p, vertices K.A K.B s⊆C := by
  classical
  let L := sameColor (!(color p)) \ C
  have opposite : ∀y∈L,color y≠color p := by
    intro y ym
    have col := mem_sameColor.mp (Finset.mem_sdiff.mp ym).1
    exact fun e => negFlip _ (col.symm.trans e)
  obtain ⟨s,sp,apart,hit⟩ := backup K.disjoint K.width K.covers p L opposite
  refine ⟨s,sp,fun q qm => ?_⟩
  by_cases h : color q=color p
  · by_cases eq : q=p
    · exact eq ▸ pm
    obtain ⟨y,ym,adj⟩ := hit q qm h eq
    exact (cov q y adj).resolve_right (Finset.mem_sdiff.mp ym).2
  · by_contra qn
    exact Finset.disjoint_left.mp apart qm (Finset.mem_sdiff.mpr
      ⟨mem_sameColor.mpr (boolOpposite (Ne.symm h)),qn⟩)

/-- T is a set of tagged vertices. Z consists of opposite vertices whose
pencils miss T. Eligible signs must avoid Z. -/
noncomputable def eligible (K : Candidate) (f : V→OperandId 20) (c : Bool) (Z : Finset V) :=
  (freeFor K f c ∪ unpairedCoreSigns K f c).filter fun s => Disjoint (vertices K.A K.B s) Z

theorem exposedWitness (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} {T Z : Finset V} (ts : T⊆tagged f c) (zs : Z⊆sameColor (!c))
    (apart : ∀q∈T,∀y∈Z,q∉near y) {p} (pt : p∈T) :
    ∃s∈eligible K f c Z, p∈vertices K.A K.B s ∧
      ∃m∈tagged f (!c), f m=f p ∧ ∀q∈T,q∈vertices K.A K.B s → q≠p → q∈near m := by
  classical
  have tag := ts pt
  have pc := mem_sameColor.mp (Finset.mem_filter.mp tag).1
  obtain ⟨m,mc,mp,_⟩ := tagPartner ho tag
  have mt : m∈tagged f (!c) := Finset.mem_filter.mpr ⟨mem_sameColor.mpr mc,mp ▸ (Finset.mem_filter.mp tag).2⟩
  have op : ∀y∈insert m Z,color y≠color p := by
    intro y ym eq
    have col : color y=(!c) := by rcases Finset.mem_insert.mp ym with rfl|h; exact mc; exact mem_sameColor.mp (zs h)
    exact negFlip c (col.symm.trans (eq.trans pc))
  obtain ⟨s,sp,dis,loc⟩ := backup K.disjoint K.width K.covers p (insert m Z) op
  have hit := mem_positions.mp sp
  have nf : s≠f p := fun eq => Finset.disjoint_left.mp dis (eq ▸ mp ▸ (ho m).1) (Finset.mem_insert_self ..)
  have dest := backupSignDestination K ho pref pc hit nf
  refine ⟨s,Finset.mem_filter.mpr ⟨dest,Finset.disjoint_left.mpr (fun _ h z => Finset.disjoint_left.mp dis h (Finset.mem_insert_of_mem z))⟩,hit,m,mt,mp,?_⟩
  intro q qt qs qp
  have qc := mem_sameColor.mp (Finset.mem_filter.mp (ts qt)).1
  obtain ⟨y,ym,adj⟩ := loc q qs (qc.trans pc.symm) qp
  have nq := near_mem.mpr adj.symm
  rcases Finset.mem_insert.mp ym with rfl|z
  · exact nq
  · exact (apart q qt y z nq).elim

theorem eligiblePure (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) {c Z}
    (unpaired : core K.A K.B (!c) \ tagged f (!c) ⊆ Z)
    (mixedHit : ∀s∈mixed K f c, ¬Disjoint (vertices K.A K.B s) Z) :
    eligible K f c Z⊆pureSigns K f c := by
  intro s sm
  obtain ⟨d,dis⟩ := Finset.mem_filter.mp sm
  rcases Finset.mem_union.mp d with fr|os
  · by_contra np
    exact mixedHit s (Finset.mem_sdiff.mpr ⟨fr,np⟩) dis
  · obtain ⟨u,um,us⟩ := Finset.mem_image.mp os
    exact (Finset.disjoint_left.mp dis (us ▸ (ho u).1) (unpaired um)).elim
end Cached8101.Cross
#print axioms Cached8101.Cross.localContained
#print axioms Cached8101.Cross.exposedWitness
#print axioms Cached8101.Cross.eligiblePure
