import PEqualNP.Research.L_meta_8101.L_meta_8101_SingleFullPencil
namespace Cached8101
open SixCore (core coreMem)

/-- A pencil not owned by an unpaired opposite core vertex is forced into
each owned operand for which four neighbors survive omission. -/
theorem outsidePencilClients (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) {c a} (outside : a ∉ core K.A K.B (!c) \ tagged f (!c))
    {p} (hp : p ∈ core K.A K.B c) (need : 4 ≤ (near a ∩ (core K.A K.B c).erase p).card) :
    a ∈ vertices K.A K.B (f p) := by
  classical
  by_contra miss
  obtain ⟨y,hy,opp⟩ := otherOnOwned ho hp
  have yc : color y = !c := by revert opp; cases c <;> cases color y <;> decide
  obtain ⟨X,hx,width,_,omits⟩ := usableBackupOwners K ho pref four hp
  have covers : ∀ q ∈ (core K.A K.B c).erase p, q ∈ near y ∨ ∃ w ∈ X, q ∈ near w := by
    intro q hq
    rcases omits q hq with all | ⟨w,wx,qw,_⟩
    · exact .inl (near_mem.mpr (all y hy yc).symm)
    · exact .inr ⟨w,wx,qw⟩
  exact outside (hx (forcePencil (a := a) (m := y) width (fun e => miss (e ▸ hy)) covers need))

theorem distinctClientWidth (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) {a c} {F : Finset V} (colored : F ⊆ sameColor c)
    (uses : ∀ p ∈ F, a ∈ vertices K.A K.B (f p)) : F.card ≤ 4 := by
  classical
  have sub : F.image f ⊆ positions K.A K.B a := by
    rintro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    exact mem_positions.mpr (uses p hp)
  have eq := Finset.card_image_of_injOn (f := f) (s := F)
    (fun p hp q hq e => sameOwnerInjective ho ((mem_sameColor.mp (colored hp)).trans
      (mem_sameColor.mp (colored hq)).symm) e)
  exact eq ▸ ((Finset.card_le_card sub).trans (positions_card K.disjoint K.width a))

theorem corePencilsAtMostFour (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) (c : Bool) (a : V) : (near a ∩ core K.A K.B c).card ≤ 4 := by
  classical
  by_contra! large
  have eq : near a ∩ core K.A K.B c = near a := Finset.eq_of_subset_of_card_le
    Finset.inter_subset_left (by rw [nearFive]; omega)
  have full : near a ⊆ core K.A K.B c := fun q hq => (Finset.mem_inter.mp (eq ▸ hq)).2
  by_cases ha : a ∈ core K.A K.B (!c) \ tagged f (!c)
  · exact noFullCorePencil K ho pref four ha full
  · have cap := distinctClientWidth K ho (a := a) (F := near a) (c := c)
        (fun q hq => mem_sameColor.mpr (coreMem.mp (full hq)).1)
        (fun q hq => outsidePencilClients K ho pref four ha (full hq) (fourAfterOmit full))
    rw [nearFive] at cap
    omega

theorem fourSecantOwner (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) {c a} (large : 9 ≤ (core K.A K.B c).card)
    (sec : (near a ∩ core K.A K.B c).card = 4) :
    a ∈ core K.A K.B (!c) \ tagged f (!c) := by
  classical
  by_contra out
  let D := core K.A K.B c
  let R := D \ near a
  have cap := distinctClientWidth K ho (a := a) (F := R) (c := c)
    (fun q hq => mem_sameColor.mpr (coreMem.mp (Finset.mem_sdiff.mp hq).1).1) (by
      intro p hp
      obtain ⟨pd,pa⟩ := Finset.mem_sdiff.mp hp
      apply outsidePencilClients K ho pref four out pd
      have sub : near a ∩ D ⊆ near a ∩ D.erase p := by
        intro q hq
        obtain ⟨qa,qd⟩ := Finset.mem_inter.mp hq
        exact Finset.mem_inter.mpr ⟨qa,Finset.mem_erase.mpr ⟨fun e => pa (e ▸ qa),qd⟩⟩
      exact sec ▸ Finset.card_le_card sub)
  have cnt := Finset.card_sdiff_add_card_inter D (near a)
  rw [Finset.inter_comm D] at cnt
  change R.card + (near a ∩ D).card = D.card at cnt
  change 9 ≤ D.card at large
  change (near a ∩ D).card = 4 at sec
  omega

end Cached8101
#print axioms Cached8101.corePencilsAtMostFour
#print axioms Cached8101.fourSecantOwner
