import PEqualNP.Research.L_meta_8101.L_meta_8101_AfterEightAsymmetric
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices near

theorem mustUseThird (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c j h} (fr : Frame K f c j h) (nine : 9 ≤ (core K.A K.B c).card) (opp : (core K.A K.B (!c)).card ≤ 9) :
    ¬ Disjoint (core K.A K.B c) (vertices K.A K.B h) := by
  classical
  intro sep
  have broad := broadOf K ho fr (fun _ hp _ => Finset.disjoint_left.mp sep hp)
  have only : OnlyOwned K f c := by
    intro s sf
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p pc
    obtain ⟨pd,ps,_⟩ := Finset.mem_filter.mp pc
    rcases fr.free s sf with rfl|rfl
    · have sub : core K.A K.B c ⊆ sector K c s := fun q qd => Finset.mem_inter.mpr ⟨broad.broad qd,mem_sameColor.mpr (coreMem.mp qd).1⟩
      have cap := (Finset.card_le_card sub).trans (activeSix K f c s (Finset.card_pos.mpr ⟨p,pc⟩))
      omega
    · exact Finset.disjoint_left.mp sep pd (Finset.mem_inter.mp ps).1
  exact noOwnedOnlyLarge K ho pref five (fullOmissionOfDisjoint K ho pref fr sep) only nine opp

theorem tenOppositeWidthOne (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c j h} (fr : Frame K f c j h) (ten : 10 ≤ (core K.A K.B c).card) (opp : (core K.A K.B (!c)).card ≤ 9) :
    (sector K (!c) h).card ≤ 1 := by
  by_contra! two
  have broad := broadOfMixed K ho fr (Finset.card_pos.mp (by omega : 0 < (sector K (!c) h).card))
  exact mustUseThird K ho pref five fr (by omega) opp (largeAvoidsMixed K ho pref broad five ten two)

theorem nineExceptionalData (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c j h} (fr : Frame K f c j h) (nine : (core K.A K.B c).card = 9) {p} (pd : p ∈ core K.A K.B c)
    (ph : p ∈ vertices K.A K.B h) (two : 2 ≤ (sector K (!c) h).card) :
    (sector K (!c) (f p)).card = 1 ∧ (backupsOf K f c p).card = 1 ∧
      Disjoint (sector K (!c) (f p)) (sector K (!c) h) ∧
      Clean K f c ((core K.A K.B c).erase p) := by
  classical
  let C := core K.A K.B c
  let D := C.erase p
  let F := backupsOf K f c p
  have broad := broadOfMixed K ho fr (Finset.card_pos.mp (by omega : 0 < (sector K (!c) h).card))
  have one := mixedMeetsAtMostOne K ho pref five broad nine.ge two
  have clean : Clean K f c D := cleanErase K ho pref five broad (fun q qd qh =>
    Finset.card_le_one.mp one q (Finset.mem_inter.mpr ⟨qd,qh⟩) p (Finset.mem_inter.mpr ⟨pd,ph⟩))
  have dc : D.card = 8 := by dsimp only [D,C]; rw [Finset.card_erase_of_mem pd,nine]
  have out : p ∉ D := Finset.notMem_erase _ _
  have thin := twoTargetsThin K ho pref broad pd ph two clean out (by omega)
  obtain ⟨y,yp,yd⟩ := otherOnOwned ho pd
  have yo : y ∈ sector K (!c) (f p) := Finset.mem_inter.mpr ⟨yp,mem_sameColor.mpr (boolOpposite (Ne.symm yd))⟩
  have exactOne : (sector K (!c) (f p)).card = 1 := Nat.le_antisymm thin (Finset.card_pos.mpr ⟨y,yo⟩)
  have cap : F.card ≤ 1 := onlyOneBackup K ho broad pd ph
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
        near_mem.mpr (own y yp (boolOpposite (Ne.symm yd))).symm⟩
    · have wf : w ∈ F := Finset.mem_filter.mpr ⟨xsub wx,att w wx⟩
      exact Finset.mem_biUnion.mpr ⟨w,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem wf),qw⟩
  have notTwo (a) (ah : a ∈ sector K (!c) h) : 3 ≤ (insert a (insert y F)).card := by
    by_contra! few
    have le := eightArbitraryPair K ho pref clean.sub clean.rows clean.tags dc.ge (show (insert a (insert y F)).card ≤ 2 by omega)
    rw [Finset.inter_eq_left.mpr (avoid a ah)] at le
    omega
  obtain ⟨a,ah⟩ := Finset.card_pos.mp (by omega : 0 < (sector K (!c) h).card)
  have three := notTwo a ah
  have ac := Finset.card_insert_le a (insert y F)
  have yc := Finset.card_insert_le y F
  refine ⟨exactOne,by change F.card = 1; omega,?_,clean⟩
  apply Finset.disjoint_left.mpr
  intro z zo zh
  have zy := Finset.card_le_one.mp thin z zo y yo
  have cannot := notTwo y (zy ▸ zh)
  rw [Finset.insert_idem] at cannot
  omega

end Cached8101.Restricted
#print axioms Cached8101.Restricted.nineExceptionalData
#print axioms Cached8101.Restricted.tenOppositeWidthOne

