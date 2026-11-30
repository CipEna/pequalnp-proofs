import PEqualNP.Research.L_meta_8101.L_meta_8101_TagBackupDestinations
import PEqualNP.Research.L_meta_8101.L_meta_8101_TwelveBoundaryCheckpoint
namespace Cached8101
open SixCore (core coreMem taggedInCore twoForcedLines twelveRigidity)

theorem uniqueSectorCover (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c j} (unique : pureSigns K f c = {j}) {p} (pt : p ∈ tagged f c) :
    ∃ X ⊆ sameColor (!c), X.card ≤ 3 ∧ (sector K c j).erase p ⊆ X.biUnion near ∧
      ∃ l ∈ X, color l = !c ∧ f l = f p := by
  classical
  have pc := mem_sameColor.mp (Finset.mem_filter.mp pt).1
  have pd := taggedInCore ho pref c pt
  have jp : j ∈ pureSigns K f c := unique ▸ Finset.mem_singleton_self j
  have js {q} (qd : q ∈ core K.A K.B c) : q ∈ vertices K.A K.B j := by
    obtain ⟨s,hs,_,hit⟩ := corePureSign K ho (c := c) (p := q) qd
    rw [unique,Finset.mem_singleton] at hs
    exact hs ▸ (Finset.mem_inter.mp hit).1
  have pj := js pd
  obtain ⟨l,cl,el,shape⟩ := tagPartner ho pt
  let R := (positions K.A K.B p).erase j
  have other (i : R) : ∃ w ∈ vertices K.A K.B i.val, color w = !c := by
    obtain ⟨ij,ii⟩ := Finset.mem_erase.mp i.property
    have hit := mem_positions.mp ii
    by_contra! none
    have pure : vertices K.A K.B i.val ⊆ sameColor c := by
      intro q hq
      apply mem_sameColor.mpr
      by_contra ne
      exact none q hq (boolOpposite (Ne.symm ne))
    have unused := broadUnused ho hit (pc ▸ pure) (fun eq => (coreMem.mp pd).2 ⟨i.val,eq⟩)
    have hs : i.val ∈ pureSigns K f c := Finset.mem_filter.mpr ⟨memUnused.mpr unused,⟨p,hit⟩,pure⟩
    exact ij (Finset.mem_singleton.mp (unique ▸ hs))
  let g (i : R) := (other i).choose
  let X := Finset.univ.image g
  have gx (i : R) : g i ∈ vertices K.A K.B i.val ∧ color (g i) = !c := (other i).choose_spec
  refine ⟨X,?_,?_,?_,?_⟩
  · intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    exact mem_sameColor.mpr (gx i).2
  · have cap := positions_card K.disjoint K.width p
    have row := Finset.card_erase_add_one (mem_positions.mpr pj)
    change R.card + 1 = _ at row
    have le : X.card ≤ R.card := Finset.card_image_le.trans_eq (by simp)
    omega
  · intro q hq
    obtain ⟨qp,cq⟩ := Finset.mem_erase.mp hq
    have qcol := mem_sameColor.mp (Finset.mem_inter.mp cq).2
    have hp : p ∈ nearCover q := mem_nearCover.mpr (.inl ⟨pc.trans qcol.symm,qp.symm⟩)
    obtain ⟨s,hs,ok⟩ := mem_realized K.covers (nearCovers q) (nearMinimal q) hp
    have sR : s ∈ R := Finset.mem_erase.mpr ⟨fun e => (by
      have h := mem_nearCover.mp (ok (e ▸ (Finset.mem_inter.mp cq).1))
      simp at h : False),hs⟩
    let i : R := ⟨s,sR⟩
    have h := mem_nearCover.mp (ok (gx i).1)
    have adj := h.resolve_left (fun e => negFlip c ((gx i).2.symm.trans (e.1.trans qcol)))
    exact Finset.mem_biUnion.mpr ⟨g i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,near_mem.mpr adj.symm⟩

  · have hl : l ∈ vertices K.A K.B (f p) := by simp [shape]
    have notj : f p ≠ j := memUnused.mp (Finset.mem_filter.mp jp).1 p
    let i : R := ⟨f p,Finset.mem_erase.mpr ⟨notj,mem_positions.mpr (ho p).1⟩⟩
    have gm : g i ∈ vertices K.A K.B (f p) := (gx i).1
    rw [shape,Finset.mem_insert,Finset.mem_singleton] at gm
    have eq := gm.resolve_left (fun h => negFlip c ((gx i).2.symm.trans ((congrArg color h).trans pc)))
    exact ⟨l,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩,cl,el⟩


/-- Four distinct tag mates cannot all have three-pencil covers of a
twelve-point subset after their individual omissions. -/
theorem uniqueSectorEleven (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c j} (unique : pureSigns K f c = {j}) (tags : 4 ≤ (tagged f c).card) :
    (sector K c j).card ≤ 11 := by
  classical
  by_contra! large
  obtain ⟨D,subD,size⟩ := Finset.exists_subset_card_eq (show 12 ≤ (sector K c j).card by omega)
  obtain ⟨T,subT,fourT⟩ := Finset.exists_subset_card_eq tags
  let data (p : T) := uniqueSectorCover K ho pref unique (subT p.property)
  let families (p : T) := (data p).choose
  have cx (p : T) : families p ⊆ sameColor (!c) := (data p).choose_spec.1
  have width (p : T) : (families p).card ≤ 3 := (data p).choose_spec.2.1
  have cover (p : T) : D.erase p.val ⊆ (families p).biUnion near := by
    intro q hq
    obtain ⟨qp,qd⟩ := Finset.mem_erase.mp hq
    exact (data p).choose_spec.2.2.1 (Finset.mem_erase.mpr ⟨qp,subD qd⟩)
  have noCommon (X : Finset V) (sx : X.card ≤ 3) (sub : ∀ p, families p ⊆ X) : False := by
    have mate (p : T) : ∃ l ∈ X, f l = f p.val := by
      obtain ⟨l,hl,_,e⟩ := (data p).choose_spec.2.2.2
      exact ⟨l,sub p hl,e⟩
    let g (p : T) : X := ⟨(mate p).choose,(mate p).choose_spec.1⟩
    have sp (p : T) : f (g p).val = f p.val := (mate p).choose_spec.2
    have inj : Function.Injective g := by
      intro p q eq
      have cp := mem_sameColor.mp (Finset.mem_filter.mp (subT p.property)).1
      have cq := mem_sameColor.mp (Finset.mem_filter.mp (subT q.property)).1
      exact Subtype.ext (sameOwnerInjective ho (cp.trans cq.symm)
        ((sp p).symm.trans ((congrArg (fun m : X => f m.val) eq).trans (sp q))))
    have le : T.card ≤ X.card := by simpa using Fintype.card_le_of_injective g inj
    omega
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  let r : T := ⟨z,hz⟩
  have diff : ∃ p : T, families p ≠ families r := by
    by_contra! same
    exact noCommon (families r) (width r) (fun p => (same p).subset)
  obtain ⟨p,hp⟩ := diff
  obtain ⟨two,full⟩ := twoForcedLines size (cx p) (width p) (width r) hp (cover p) (cover r)
  obtain ⟨X,sx,sub⟩ := twelveRigidity size fourT
    (Finset.inter_subset_left.trans (cx p)) two full families width cover
  exact noCommon X sx sub

end Cached8101
#print axioms Cached8101.uniqueSectorEleven
