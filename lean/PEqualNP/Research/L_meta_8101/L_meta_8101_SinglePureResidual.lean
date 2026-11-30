import PEqualNP.Research.L_meta_8101.L_meta_8101_SingleOmissionSecants
namespace Cached8101.Split
open SixCore (core coreMem taggedInCore)

noncomputable def ownedRegion (K : Candidate) (f : V → OperandId 20) (c : Bool) :=
  (unpairedCoreSigns K f c).biUnion (sector K c)

theorem oppositeClientWidth (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) {a c} {F : Finset V} (colored : F ⊆ sameColor c)
    (opp : color a = !c) (uses : ∀ p ∈ F, a ∈ vertices K.A K.B (f p)) : F.card ≤ 3 := by
  classical
  obtain ⟨j,aj,pure⟩ := pureSide K.covers a
  let P := positions K.A K.B a
  have sub : F.image f ⊆ P.erase j := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    have ne : f p ≠ j := by
      intro e
      have pc := mem_sameColor.mp (colored hp)
      have nc := mem_sameColor.mp (pure (e ▸ (ho p).1))
      exact negFlip c (opp.symm.trans (nc.symm.trans pc))
    exact Finset.mem_erase.mpr ⟨ne,mem_positions.mpr (uses p hp)⟩
  have eq := Finset.card_image_of_injOn (f := f) (s := F)
    (fun p hp q hq e => sameOwnerInjective ho ((mem_sameColor.mp (colored hp)).trans (mem_sameColor.mp (colored hq)).symm) e)
  have le := Finset.card_le_card sub
  have erase := Finset.card_erase_add_one (show j ∈ P from mem_positions.mpr aj)
  have cap : P.card ≤ 4 := positions_card K.disjoint K.width a
  omega

/-- Four rows would force all four opposite targets to coincide, exceeding
the number of mixed operands available at that target. -/
theorem commonBackupCapacity (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) {c : Bool} (R : Finset V) (colored : R ⊆ sameColor c)
    (localize : ∀ p : R, ∃ y, color y = !c ∧ y ∈ vertices K.A K.B (f p.val) ∧ R.erase p.val ⊆ near y) :
    R.card ≤ 3 := by
  classical
  let y (p : R) := (localize p).choose
  have col (p : R) : color (y p) = !c := (localize p).choose_spec.1
  have att (p : R) : y p ∈ vertices K.A K.B (f p.val) := (localize p).choose_spec.2.1
  have rows (p : R) : R.erase p.val ⊆ near (y p) := (localize p).choose_spec.2.2
  change R.card ≤ 3
  by_contra! four
  obtain ⟨r,rr⟩ := Finset.card_pos.mp (show 0 < R.card by omega)
  let b : R := ⟨r,rr⟩
  have eq (p : R) : y p = y b := by
    by_contra ne
    have sep : b.val ≠ p.val := fun e => ne (congrArg y (Subtype.ext e.symm))
    have sub : (R.erase p.val).erase b.val ⊆ near (y p) ∩ near (y b) := by
      intro t ht
      obtain ⟨tr,th⟩ := Finset.mem_erase.mp ht
      exact Finset.mem_inter.mpr ⟨rows p th,rows b (Finset.mem_erase.mpr ⟨tr,(Finset.mem_erase.mp th).2⟩)⟩
    have le := (Finset.card_le_card sub).trans (commonSmall _ _ ne)
    have e1 := Finset.card_erase_add_one p.property
    have e2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨sep,b.property⟩ : b.val ∈ R.erase p.val)
    omega
  have limit := oppositeClientWidth K ho (a := y b) colored (col b)
    (fun p hp => eq (⟨p,hp⟩ : R) ▸ att ⟨p,hp⟩)
  omega

theorem residualThree (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (c : Bool) (large : 12 ≤ (core K.A K.B c).card) :
    (core K.A K.B c \ ownedRegion K f c).card ≤ 3 := by
  classical
  let D := core K.A K.B c
  let F := freeFor K f c
  let R := D \ ownedRegion K f c
  have fw : F.card ≤ 2 := fiveFreeWidth K ho pref five c
  have missing : ∃ s ∈ F, ¬inOnePencilWithException K c s := by
    by_contra! all
    have le := (Finset.card_le_card (coreInFree K ho c)).trans (pencilUnionSize K c F all)
    omega
  obtain ⟨bad,hb,impossible⟩ := missing
  have er := Finset.card_erase_add_one hb
  have cap : (F.erase bad).card ≤ 1 := by omega
  have localize (p : R) : ∃ y, color y = !c ∧ y ∈ vertices K.A K.B (f p.val) ∧
      ∃ s ∈ F.erase bad, p.val ∈ sector K c s ∧ (sector K c s).erase p.val ⊆ near y := by
    obtain ⟨hp,out⟩ := Finset.mem_sdiff.mp p.property
    obtain ⟨y,yt,diff⟩ := otherOnOwned (c := c) (p := p.val) ho hp
    have yc := boolOpposite (Ne.symm diff)
    obtain ⟨s,hs,ps,sub⟩ := localizedOwnerDestination K ho pref (c := c) (p := p.val) (y := y) (coreMem.mp hp).1 yc yt
    obtain ⟨dest,shape⟩ := Finset.mem_filter.mp hs
    have inF : s ∈ F := (Finset.mem_union.mp dest).resolve_right (fun hu => out (Finset.mem_biUnion.mpr ⟨s,hu,ps⟩))
    exact ⟨y,yc,yt,s,Finset.mem_erase.mpr ⟨fun e => impossible (e ▸ shape),inF⟩,ps,sub⟩
  let y (p : R) := (localize p).choose
  have col (p : R) : color (y p) = !c := (localize p).choose_spec.1
  have att (p : R) : y p ∈ vertices K.A K.B (f p.val) := (localize p).choose_spec.2.1
  have rows (p : R) : R.erase p.val ⊆ near (y p) := by
    obtain ⟨s,hs,_,a⟩ := (localize p).choose_spec.2.2
    intro t ht
    obtain ⟨tp,tr⟩ := Finset.mem_erase.mp ht
    obtain ⟨u,hu,ut,_⟩ := (localize (⟨t,tr⟩ : R)).choose_spec.2.2
    exact a (Finset.mem_erase.mpr ⟨tp,(Finset.card_le_one.mp cap u hu s hs) ▸ ut⟩)
  exact commonBackupCapacity K ho R
    (fun p hp => mem_sameColor.mpr (coreMem.mp (Finset.mem_sdiff.mp hp).1).1)
    (fun p => ⟨y p,col p,att p,rows p⟩)

end Cached8101.Split
#print axioms Cached8101.Split.commonBackupCapacity
#print axioms Cached8101.Split.residualThree
