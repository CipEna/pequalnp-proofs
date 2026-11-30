import PEqualNP.Research.L_meta_8101.L_meta_8101_NineBackups
namespace Cached8101
open SixCore (core coreMem taggedInCore)

/-- The color parameter is the color of the clients. -/
noncomputable def smallOwners (K : Candidate) (f : V → OperandId 20) (c : Bool) : Finset V :=
  (extraOwners K f (!c)).filter fun w => (coreClients K f c w).card ≤ 2

/-- Three distinct clients of p require a backup owner carrying at most two
core clients: a larger owner can localize at only one of the three clients. -/
theorem largeNeedsSmall (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) {c p} (pd : p ∈ core K.A K.B c)
    (large : 7 ≤ (core K.A K.B c).card) (many : 3 ≤ (coreClients K f (!c) p).card) :
    ∃ w ∈ smallOwners K f c, p ∈ coreClients K f c w := by
  classical
  by_contra! none
  let C := coreClients K f (!c) p
  let F := backupsOf K f c p
  have located (y : C) : ∃ w ∈ F, ∀ t ∈ (coreClients K f c w).erase p, t ∈ near y.val := by
    obtain ⟨yd,yp⟩ := Finset.mem_filter.mp y.property
    have yc := (coreMem.mp yd).1
    obtain ⟨w,wu,pw,loc⟩ := localizedCoreBackup K ho pref four pd large yp (fun e => negFlip c (yc.symm.trans e))
    refine ⟨w,Finset.mem_filter.mpr ⟨wu,pw⟩,?_⟩
    intro t ht
    obtain ⟨tp,tc⟩ := Finset.mem_erase.mp ht
    obtain ⟨td,tw⟩ := Finset.mem_filter.mp tc
    exact near_mem.mpr (loc t tw (coreMem.mp td).1 tp).symm
  let g (y : C) : F := ⟨(located y).choose,(located y).choose_spec.1⟩
  have spec (y : C) : (coreClients K f c (g y).val).erase p ⊆ near y.val := (located y).choose_spec.2
  have inj : Function.Injective g := by
    intro y z eq
    by_contra neq
    have nz : y.val ≠ z.val := fun e => neq (Subtype.ext e)
    let w := (g y).val
    have wf : w ∈ F := (g y).property
    obtain ⟨wu,pw⟩ := Finset.mem_filter.mp wf
    have pc : p ∈ coreClients K f c w := Finset.mem_filter.mpr ⟨pd,pw⟩
    have wide : 3 ≤ (coreClients K f c w).card := by
      by_contra! sm
      exact none w (Finset.mem_filter.mpr ⟨wu,by omega⟩) pc
    have eqw : w = (g z).val := congrArg Subtype.val eq
    have sub : (coreClients K f c w).erase p ⊆ near y.val ∩ near z.val := by
      intro t ht
      exact Finset.mem_inter.mpr ⟨spec y ht,spec z (eqw ▸ ht)⟩
    have b := (Finset.card_le_card sub).trans (commonSmall y.val z.val nz)
    have erased := Finset.card_erase_add_one pc
    omega
  have le : C.card ≤ F.card := by simpa using Fintype.card_le_of_injective g inj
  have width : F.card ≤ 2 := actualBackupWidth K ho pd
  change 3 ≤ C.card at many
  omega

/-- With nine vertices on both sides, at most one of the five unpaired owners
on the opposite side can have two or fewer core clients. -/
theorem nineFewSmall (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) {c} (nine : (core K.A K.B c).card = 9)
    (other : (core K.A K.B (!c)).card = 9) : (smallOwners K f c).card ≤ 1 := by
  classical
  let U := extraOwners K f (!c)
  let S := smallOwners K f c
  let C := coreClients K f c
  have su : S ⊆ U := Finset.filter_subset _ _
  have five : U.card = 5 := by
    have cnt := (taggedCount ho (!c)).trans four
    have diff := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
    change (core K.A K.B (!c) \ tagged f (!c)).card = 5
    omega
  have mass : ∑ w ∈ U, (C w).card = 18 := by
    calc
      _ = ∑ p ∈ core K.A K.B c, (backupsOf K f c p).card := by
        simp only [U,C,coreClients,backupsOf,Finset.card_eq_sum_ones,Finset.sum_filter]
        exact Finset.sum_comm
      _ = ∑ _p ∈ core K.A K.B c, 2 := Finset.sum_congr rfl
        (fun p hp => nineHasTwoBackups K ho pref four hp (by omega))
      _ = 18 := by simp [nine]
  have low : ∑ w ∈ S, (C w).card ≤ S.card * 2 := calc
    _ ≤ ∑ _w ∈ S, 2 := Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2
    _ = _ := by simp
  have rest : ∑ w ∈ U \ S, (C w).card ≤ (U \ S).card * 4 := calc
    _ ≤ ∑ _w ∈ U \ S, 4 := Finset.sum_le_sum fun w hw =>
      nineClientBound K ho pref four (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).1 (by omega)
    _ = _ := by simp
  have total := Finset.sum_sdiff su (f := fun w => (C w).card)
  have sizes := Finset.card_sdiff_add_card_eq_card su
  change S.card ≤ 1
  omega

end Cached8101
#print axioms Cached8101.largeNeedsSmall
#print axioms Cached8101.nineFewSmall
