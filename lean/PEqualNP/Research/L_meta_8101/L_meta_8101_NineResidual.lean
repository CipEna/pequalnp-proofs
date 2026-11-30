import PEqualNP.Research.L_meta_8101.L_meta_8101_NineMixedRestrictions
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices near

/-- For a wide mixed sector at a nine-core exception, the owner's opposite
point and its unique backup cover seven of the eight other points. -/
theorem nineResidual (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c j h} (fr : Frame K f c j h) (nine : (core K.A K.B c).card = 9) {p} (pd : p ∈ core K.A K.B c)
    (ph : p ∈ vertices K.A K.B h) (two : 2 ≤ (sector K (!c) h).card) :
    ∃ y w e, sector K (!c) (f p) = {y} ∧ backupsOf K f c p = {w} ∧
      ((core K.A K.B c).erase p \ (near y ∪ near w)) = {e} ∧ sector K (!c) h ⊆ near e ∧
      ((near y ∩ (core K.A K.B c).erase p).card = 4 ∨ (near w ∩ (core K.A K.B c).erase p).card = 4) := by
  classical
  let C := core K.A K.B c
  let D := C.erase p
  let F := backupsOf K f c p
  obtain ⟨ys,ws,_,clean⟩ := nineExceptionalData K ho pref five fr nine pd ph two
  have broad := broadOfMixed K ho fr (Finset.card_pos.mp (by omega : 0 < (sector K (!c) h).card))
  have dc : D.card = 8 := by dsimp only [D,C]; rw [Finset.card_erase_of_mem pd,nine]
  have out : p ∉ D := Finset.notMem_erase _ _
  obtain ⟨y,yset⟩ := Finset.card_eq_one.mp ys
  obtain ⟨w,wset⟩ := Finset.card_eq_one.mp ws
  have yo : y ∈ sector K (!c) (f p) := yset ▸ Finset.mem_singleton_self _
  have yp := (Finset.mem_inter.mp yo).1
  have yc := mem_sameColor.mp (Finset.mem_inter.mp yo).2
  have avoid (a) (ah : a ∈ sector K (!c) h) : D ⊆ (insert a (insert y F)).biUnion near := by
    let Q := D \ near a
    have sub : Q ⊆ C := Finset.sdiff_subset.trans clean.sub
    have row := rowOfBroad K ho pref broad sub pd (fun q qr _ all =>
      (Finset.mem_sdiff.mp (Finset.mem_erase.mp qr).2).2 (near_mem.mpr (all a ah).symm))
    obtain ⟨X,xsub,_,att,uses⟩ := row
    intro q qd
    by_cases qa : q ∈ near a
    · exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_insert_self _ _,qa⟩
    have qx : q ∈ Q.erase p := Finset.mem_erase.mpr ⟨fun e => out (e ▸ qd),Finset.mem_sdiff.mpr ⟨qd,qa⟩⟩
    rcases uses q qx with own|⟨w,wx,qw,_⟩
    · exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
        near_mem.mpr (own y yp yc).symm⟩
    · have wf : w ∈ F := Finset.mem_filter.mpr ⟨xsub wx,att w wx⟩
      exact Finset.mem_biUnion.mpr ⟨w,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem wf),qw⟩
  change F = {w} at wset
  let U := near y ∪ near w
  let R := D \ U
  have cov (a) (ah : a ∈ sector K (!c) h) : D ⊆ near a ∪ U := by
    simpa only [wset,U,Finset.biUnion_insert,Finset.singleton_biUnion] using avoid a ah
  have sep (a) (ah : a ∈ sector K (!c) h) : R ⊆ near a := by
    intro e er
    obtain ⟨ed,eu⟩ := Finset.mem_sdiff.mp er
    exact (Finset.mem_union.mp (cov a ah ed)).resolve_right eu
  obtain ⟨a,ah,b,bh,ab⟩ := Finset.one_lt_card.mp two
  have upper := (Finset.card_le_card (Finset.subset_inter (sep a ah) (sep b bh))).trans (commonSmall a b ab)
  have low := eightArbitraryPair K ho pref clean.sub clean.rows clean.tags dc.ge (X := {y,w})
    ((Finset.card_insert_le y {w}).trans (by simp))
  have eq : ({y,w} : Finset V).biUnion near = U := by rw [Finset.biUnion_insert,Finset.singleton_biUnion]
  rw [eq] at low
  change (D ∩ U).card ≤ 7 at low
  have add : R.card + (D ∩ U).card = D.card := Finset.card_sdiff_add_card_inter D U
  obtain ⟨e,es⟩ := Finset.card_eq_one.mp (show R.card = 1 by omega)
  have er : e ∈ R := es ▸ Finset.mem_singleton_self _
  have unionEq : D ∩ U = (near y ∩ D) ∪ (near w ∩ D) :=
    (Finset.inter_comm D U).trans (Finset.union_inter_distrib_right _ _ _)
  have le := Finset.card_union_le (near y ∩ D) (near w ∩ D)
  rw [← unionEq] at le
  have l := corePencilsAtMostFour K ho pref c clean.sub clean.rows clean.tags y
  have r := corePencilsAtMostFour K ho pref c clean.sub clean.rows clean.tags w
  change (near y ∩ D).card ≤ 4 at l
  change (near w ∩ D).card ≤ 4 at r
  refine ⟨y,w,e,yset,wset,es,fun z zh => near_mem.mpr (near_mem.mp (sep z zh er)).symm,?_⟩
  change (near y ∩ D).card = 4 ∨ (near w ∩ D).card = 4
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.nineResidual
