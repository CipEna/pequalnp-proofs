import PEqualNP.Research.L_meta_8101.L_meta_8101_FullPencilBackups
namespace Cached8101
open SixCore (core coreMem taggedInCore)

/-- A pencil hit four times after omitting p must attend p or occur in p's own side. -/
theorem forcedClientOrOwner (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) {c a p} (hp : p ∈ core K.A K.B c)
    (need : 4 ≤ (near a ∩ (core K.A K.B c).erase p).card) :
    p ∈ vertices K.A K.B (f a) ∨ a ∈ vertices K.A K.B (f p) := by
  classical
  by_contra! neither
  obtain ⟨y,hy,opp⟩ := otherOnOwned ho hp
  have yc : color y = !c := by revert opp; cases c <;> cases color y <;> decide
  obtain ⟨X,_,width,attends,omits⟩ := usableBackupOwners K ho pref four hp
  have covers : ∀ q ∈ (core K.A K.B c).erase p, q ∈ near y ∨ ∃ w ∈ X, q ∈ near w := by
    intro q hq
    rcases omits q hq with all | ⟨w,wx,qw,_⟩
    · exact .inl (near_mem.mpr (all y hy yc).symm)
    · exact .inr ⟨w,wx,qw⟩
  have ax := forcePencil (a := a) (m := y) width (fun e => neither.2 (e ▸ hy)) covers need
  exact neither.1 (attends a ax)

/-- Outside an owner's own operand, at most two same-color opposite clients
can have that owner in their distinct operands. -/
theorem twoReverseClients (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) {a d} (ha : a ∈ core K.A K.B d)
    {F : Finset V} {c : Bool} (colored : F ⊆ sameColor c)
    (rev : ∀ p ∈ F, p ∉ vertices K.A K.B (f a) ∧ a ∈ vertices K.A K.B (f p)) :
    F.card ≤ 2 := by
  classical
  obtain ⟨j,aj,_,ju⟩ := unusedPure K.covers ho (coreMem.mp ha).2
  let P := positions K.A K.B a
  have sub : F.image f ⊆ (P.erase j).erase (f a) := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨out,hit⟩ := rev p hp
    refine Finset.mem_erase.mpr ⟨fun e => out (e ▸ (ho p).1),?_⟩
    exact Finset.mem_erase.mpr ⟨ju p,mem_positions.mpr hit⟩
  have eq := Finset.card_image_of_injOn (f := f) (s := F)
    (fun p hp q hq e => sameOwnerInjective ho ((mem_sameColor.mp (colored hp)).trans
      (mem_sameColor.mp (colored hq)).symm) e)
  have b := Finset.card_le_card sub
  have first := Finset.card_erase_add_one (mem_positions.mpr aj : j ∈ P)
  have second := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ju a,mem_positions.mpr (ho a).1⟩ : f a ∈ P.erase j)
  change (P.erase j).card + 1 = P.card at first
  change ((P.erase j).erase (f a)).card + 1 = (P.erase j).card at second
  have cap : P.card ≤ 4 := positions_card K.disjoint K.width a
  omega

theorem pencilMeets {a : V} {X : Finset V} (out : a ∉ X) :
    (near a ∩ X.biUnion near).card ≤ X.card := by
  classical
  have sub : near a ∩ X.biUnion near ⊆ X.biUnion (fun w => near a ∩ near w) := by
    intro q hq
    obtain ⟨qa,hit⟩ := Finset.mem_inter.mp hq
    obtain ⟨w,wx,qw⟩ := Finset.mem_biUnion.mp hit
    exact Finset.mem_biUnion.mpr ⟨w,wx,Finset.mem_inter.mpr ⟨qa,qw⟩⟩
  have b := Finset.card_biUnion_le_card_mul X (fun w => near a ∩ near w) 1
    (fun w hw => commonSmall a w fun e => out (e ▸ hw))
  exact (Finset.card_le_card sub).trans (by simpa using b)

/-- No unpaired opposite core owner has all five of its neighbors in the core. -/
theorem noFullCorePencil (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) {c a}
    (ha : a ∈ core K.A K.B (!c) \ tagged f (!c)) (full : near a ⊆ core K.A K.B c) : False := by
  classical
  let A := vertices K.A K.B (f a)
  let R := near a ∩ A
  have exceptions : (near a \ A).card ≤ 2 := by
    apply twoReverseClients K ho (Finset.mem_sdiff.mp ha).1 (c := c)
    · intro q hq
      exact mem_sameColor.mpr (coreMem.mp (full (Finset.mem_sdiff.mp hq).1)).1
    · intro q hq
      obtain ⟨qa,out⟩ := Finset.mem_sdiff.mp hq
      exact ⟨out,(forcedClientOrOwner K ho pref four (full qa) (fourAfterOmit full)).resolve_left out⟩
  have split := Finset.card_sdiff_add_card_inter (near a) A
  change _ + R.card = _ at split
  rw [nearFive] at split
  have three : 3 ≤ R.card := by omega
  have residual {p} (hp : p ∈ tagged f c) : (R.erase p).card ≤ 2 := by
    obtain ⟨m,mt,_,X,_,width,_,omits⟩ := taggedUsable K ho pref four hp
    have am : a ≠ m := fun e => (Finset.mem_sdiff.mp ha).2 (e ▸ mt)
    have covers : ∀ q ∈ (core K.A K.B c).erase p, q ∈ near m ∨ ∃ w ∈ X, q ∈ near w := by
      intro q hq
      exact (omits q hq).imp_right fun ⟨w,wx,qw,_⟩ => ⟨w,wx,qw⟩
    have ax := forcePencil (a := a) width am covers (fourAfterOmit full)
    let Y := insert m (X.erase a)
    have out : a ∉ Y := by simp [Y,am]
    have small := Finset.card_insert_le m (X.erase a)
    have ec := Finset.card_erase_add_one ax
    have cap : Y.card ≤ 2 := by dsimp [Y]; omega
    have sub : R.erase p ⊆ near a ∩ Y.biUnion near := by
      intro q hq
      obtain ⟨qp,qr⟩ := Finset.mem_erase.mp hq
      obtain ⟨qa,hit⟩ := Finset.mem_inter.mp qr
      refine Finset.mem_inter.mpr ⟨qa,?_⟩
      rcases omits q (Finset.mem_erase.mpr ⟨qp,full qa⟩) with qm | ⟨w,wx,qw,avoid⟩
      · exact Finset.mem_biUnion.mpr ⟨m,Finset.mem_insert_self _ _,qm⟩
      · have wa : w ≠ a := fun e => avoid (e ▸ hit)
        exact Finset.mem_biUnion.mpr ⟨w,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨wa,wx⟩),qw⟩
    exact (Finset.card_le_card sub).trans ((pencilMeets out).trans cap)
  have allTags : tagged f c ⊆ R := by
    intro p hp
    by_contra out
    have b := residual hp
    rw [Finset.erase_eq_of_notMem out] at b
    omega
  have cnt := (taggedCount ho c).trans four
  have big := Finset.card_le_card allTags
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (tagged f c).card by omega)
  have b := residual hp
  have e := Finset.card_erase_add_one (allTags hp)
  omega

end Cached8101
#print axioms Cached8101.noFullCorePencil
