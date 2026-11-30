import PEqualNP.Research.L_meta_8101.L_meta_8101_SparseActivity
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)

/-- If two rows with empty backup sets both enforce their own pencil on D,
then all of D lies on a single pencil. -/
theorem atMostOneEmptyRow (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) {c D}
    (rows : ∀ p ∈ core K.A K.B c, Row K f c D p) (large : 6 ≤ D.card) :
    ((core K.A K.B c).filter (fun p => (backupsOf K f c p).card = 0)).card ≤ 1 := by
  classical
  let Z := (core K.A K.B c).filter fun p => (backupsOf K f c p).card = 0
  have forced {p} (pz : p ∈ Z) : ∃ y, D.erase p ⊆ near y := by
    obtain ⟨pd,zero⟩ := Finset.mem_filter.mp pz
    obtain ⟨y,hy,neq⟩ := otherOnOwned ho pd
    obtain ⟨X,hx,_,att,uses⟩ := rows p pd
    have inB : X ⊆ backupsOf K f c p := fun w hw => Finset.mem_filter.mpr ⟨hx hw,att w hw⟩
    have le := Finset.card_le_card inB
    have emp := Finset.card_eq_zero.mp (show X.card = 0 by omega)
    refine ⟨y,?_⟩
    intro q hq
    rcases uses q hq with all|⟨w,hw,_⟩
    · exact near_mem.mpr (all y hy (boolOpposite (Ne.symm neq))).symm
    · exact (Finset.notMem_empty w (emp ▸ hw)).elim
  apply Finset.card_le_one.mpr
  intro p pz r rz
  by_contra diff
  obtain ⟨y,py⟩ := forced pz
  obtain ⟨z,rz'⟩ := forced rz
  have eq : y = z := by
    by_contra yz
    have sub : (D.erase p).erase r ⊆ near y ∩ near z := by
      intro q hq
      obtain ⟨qr,qp⟩ := Finset.mem_erase.mp hq
      exact Finset.mem_inter.mpr ⟨py qp,rz' (Finset.mem_erase.mpr ⟨qr,(Finset.mem_erase.mp qp).2⟩)⟩
    have le := (Finset.card_le_card sub).trans (commonSmall y z yz)
    rw [Finset.card_erase_eq_ite,Finset.card_erase_eq_ite] at le
    split at le <;> split at le <;> omega
  have sub : D ⊆ near y := by
    intro q qd
    by_cases qp : q = p
    · exact eq ▸ rz' (Finset.mem_erase.mpr ⟨qp ▸ diff,qd⟩)
    · exact py (Finset.mem_erase.mpr ⟨qp,qd⟩)
  have le := (Finset.card_le_card sub).trans_eq (nearFive y)
  omega

theorem mixedBackupDemand (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c j h} (layout : Broad K f c j h) (seven : 7 ≤ (core K.A K.B c).card)
    (two : 2 ≤ (sector K (!c) h).card) :
    (paired f).card + (core K.A K.B c).card ≤ 1 + ∑ w ∈ core K.A K.B (!c), (coreClients K f c w).card := by
  classical
  obtain ⟨y,hy,z,hz,yz⟩ := Finset.one_lt_card.mp two
  let C := core K.A K.B c
  let E := near y ∩ near z
  let D := C \ E
  have cap : E.card ≤ 1 := commonSmall y z yz
  have inter : (C ∩ E).card ≤ E.card := Finset.card_le_card Finset.inter_subset_right
  have size := Finset.card_sdiff_add_card_inter C E
  change D.card + _ = C.card at size
  change 7 ≤ C.card at seven
  have rows (p) (pd : p ∈ C) : Row K f c D p := by
    apply rowOfBroad K ho pref layout Finset.sdiff_subset pd
    intro q hq _ all
    exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hq).2).2 (Finset.mem_inter.mpr
      ⟨near_mem.mpr (all y hy).symm,near_mem.mpr (all z hz).symm⟩)
  let Z := C.filter fun p => (backupsOf K f c p).card = 0
  let R := C \ Z
  have small : Z.card ≤ 1 := atMostOneEmptyRow K ho rows (by omega)
  have count : R.card + Z.card = C.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  let n (p : V) := if p ∈ R then 1 else 0
  have req (p) (hp : p ∈ C) : n p ≤ (backupsOf K f c p).card := by
    by_cases hr : p ∈ R
    · simp only [n,if_pos hr]
      by_contra! zero
      exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨hp,by omega⟩)
    · simp [n,hr]
  have le := variableDemand K ho pref c n req
  have tally : R.card = ∑ p ∈ C, n p := Finset.card_eq_sum_ite (show R ⊆ C from Finset.sdiff_subset)
  change (paired f).card + (∑ p ∈ C, n p) ≤ _ at le
  change (paired f).card + C.card ≤ _
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.mixedBackupDemand

