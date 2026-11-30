import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenTenExcluded
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)

theorem pureWitnesses (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) {c j} (unique : pureSigns K f c = {j})
    {p} (pd : p ∈ core K.A K.B c) :
    core K.A K.B c ⊆ vertices K.A K.B j ∧
    ∀ i ∈ (positions K.A K.B p).erase j, (sector K (!c) i).Nonempty := by
  classical
  have pc := (coreMem.mp pd).1
  constructor
  · intro q qd
    obtain ⟨s,hs,_,hit⟩ := corePureSign K ho qd
    rw [unique,Finset.mem_singleton] at hs
    exact hs ▸ (Finset.mem_inter.mp hit).1
  intro i hi
  obtain ⟨ij,ii⟩ := Finset.mem_erase.mp hi
  have hit := mem_positions.mp ii
  by_contra no
  have pure : vertices K.A K.B i ⊆ sameColor c := by
    intro q hq
    apply mem_sameColor.mpr
    by_contra ne
    exact no ⟨q,Finset.mem_inter.mpr ⟨hq,mem_sameColor.mpr (boolOpposite (Ne.symm ne))⟩⟩
  have unused := broadUnused ho hit (pc ▸ pure) (fun eq => (coreMem.mp pd).2 ⟨i,eq⟩)
  have hs : i ∈ pureSigns K f c := Finset.mem_filter.mpr ⟨memUnused.mpr unused,⟨p,hit⟩,pure⟩
  exact ij (Finset.mem_singleton.mp (unique ▸ hs))

theorem chosenPencils (K : Candidate) {c j p} (broad : core K.A K.B c ⊆ vertices K.A K.B j)
    (pd : p ∈ core K.A K.B c) {P : V → Prop}
    (other : ∀ i ∈ (positions K.A K.B p).erase j, ∃ w ∈ sector K (!c) i, P w) :
    ∃ X : Finset V, (∀ w ∈ X, P w) ∧ X.card ≤ 3 ∧ (core K.A K.B c).erase p ⊆ X.biUnion near := by
  classical
  have pc := (coreMem.mp pd).1
  let R := (positions K.A K.B p).erase j
  let g (i : R) := (other i.val i.property).choose
  have gx (i : R) : g i ∈ sector K (!c) i.val ∧ P (g i) := (other i.val i.property).choose_spec
  let X := Finset.univ.image g
  refine ⟨X,?_,?_,?_⟩
  · intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    exact (gx i).2
  · have cap := positions_card K.disjoint K.width p
    have row := Finset.card_erase_add_one (mem_positions.mpr (broad pd))
    change R.card + 1 = _ at row
    have le : X.card ≤ R.card := Finset.card_image_le.trans_eq (by simp)
    omega
  · intro q hq
    obtain ⟨qp,cq⟩ := Finset.mem_erase.mp hq
    have qc := (coreMem.mp cq).1
    have hp : p ∈ nearCover q := mem_nearCover.mpr (.inl ⟨pc.trans qc.symm,qp.symm⟩)
    obtain ⟨s,hs,ok⟩ := mem_realized K.covers (nearCovers q) (nearMinimal q) hp
    have sR : s ∈ R := Finset.mem_erase.mpr ⟨fun e => (by
      have h := mem_nearCover.mp (ok (e ▸ broad cq))
      simp at h : False),hs⟩
    let i : R := ⟨s,sR⟩
    have h := mem_nearCover.mp (ok (Finset.mem_inter.mp (gx i).1).1)
    have yc := mem_sameColor.mp (Finset.mem_inter.mp (gx i).1).2
    have adj := h.resolve_left (fun e => negFlip c (yc.symm.trans (e.1.trans qc)))
    exact Finset.mem_biUnion.mpr ⟨g i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,near_mem.mpr adj.symm⟩

theorem avoidTaggedPencil (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) {c j} (unique : pureSigns K f c = {j})
    {p a} (pt : p ∈ tagged f c) (atg : a ∈ tagged f (!c)) (ne : f p ≠ f a) :
    (near a ∩ (core K.A K.B c).erase p).card ≤ 3 := by
  classical
  have pd := taggedInCore ho pref c pt
  have pc := (coreMem.mp pd).1
  have ac := mem_sameColor.mp (Finset.mem_filter.mp atg).1
  obtain ⟨broad,hits⟩ := pureWitnesses K ho unique pd
  have choose (i) (ir : i ∈ (positions K.A K.B p).erase j) : ∃ w ∈ sector K (!c) i, w ≠ a := by
    by_contra! only
    obtain ⟨y,ys⟩ := hits i ir
    have ai : a ∈ vertices K.A K.B i := only y ys ▸ (Finset.mem_inter.mp ys).1
    have admit : Owns K.A K.B a i := ⟨ai,fun w hi wc => only w (Finset.mem_inter.mpr ⟨hi,mem_sameColor.mpr (wc.trans ac)⟩)⟩
    by_cases eq : i = f p
    · obtain ⟨m,mc,mp,_⟩ := tagPartner ho pt
      have ms : m ∈ sector K (!c) i := Finset.mem_inter.mpr ⟨eq ▸ mp ▸ (ho m).1,mem_sameColor.mpr mc⟩
      exact ne (mp.symm.trans (congrArg f (only m ms)))
    rcases Finset.mem_union.mp (backupSignDestination K ho pref pc (mem_positions.mp (Finset.mem_erase.mp ir).2) eq) with free|own
    · exact fiveTagCannotOwnUnused K ho pref five atg (memUnused.mp (Finset.mem_sdiff.mp free).1) admit
    · obtain ⟨w,wu,wi⟩ := Finset.mem_image.mp own
      obtain ⟨wd,wt⟩ := Finset.mem_sdiff.mp wu
      have ws : w ∈ sector K (!c) i := Finset.mem_inter.mpr ⟨wi ▸ (ho w).1,mem_sameColor.mpr (coreMem.mp wd).1⟩
      exact wt (only w ws ▸ atg)
  obtain ⟨X,avoid,width,cov⟩ := chosenPencils K broad pd choose
  exact (Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl cov)).trans
    ((pencilMeets (fun ax => avoid a ax rfl)).trans width)

theorem noTaggedFull (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) {c j} (unique : pureSigns K f c = {j})
    {a} (atg : a ∈ tagged f (!c)) (full : near a ⊆ core K.A K.B c) : False := by
  have n := (taggedCount ho c).trans five
  obtain ⟨p,pt,q,qt,pq⟩ := Finset.one_lt_card.mp (show 1 < (tagged f c).card by omega)
  have diff : f p ≠ f q := fun eq => pq (sameOwnerInjective ho
    ((mem_sameColor.mp (Finset.mem_filter.mp pt).1).trans (mem_sameColor.mp (Finset.mem_filter.mp qt).1).symm) eq)
  have deny (r) (rt : r ∈ tagged f c) (ne : f r ≠ f a) : False := by
    have lo := fourAfterOmit (p := r) full
    have hi := avoidTaggedPencil K ho pref five unique rt atg ne
    omega
  by_cases eq : f p = f a
  · exact deny q qt (fun e => diff (eq.trans e.symm))
  · exact deny p pt eq

end Cached8101.Restricted
#print axioms Cached8101.Restricted.noTaggedFull
