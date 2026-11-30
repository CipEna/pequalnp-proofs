import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveSharedCheckpoint
namespace Cached8101
open SixCore (core coreMem taggedInCore taggedEquiv)

/-- Tagged vertices on the six-vertex color which also occur in an unpaired
owned sign on the other color. -/
def repeatedTagPred (K : Candidate) (f : V → OperandId 20) (d : Bool) (y : V) : Prop :=
  ∃ w ∈ core K.A K.B (!d) \ tagged f (!d), y ∈ vertices K.A K.B (f w)

noncomputable def repeatedTags (K : Candidate) (f : V → OperandId 20) (d : Bool) :=
  @Finset.filter V (repeatedTagPred K f d) (Classical.decPred _) (tagged f d)

theorem memRepeated {K : Candidate} {f : V → OperandId 20} {d y} :
    y ∈ repeatedTags K f d ↔ y ∈ tagged f d ∧ repeatedTagPred K f d y := by
  classical
  exact Finset.mem_filter

theorem fourRepeatOnSix (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) {d} (six : (core K.A K.B d).card = 6) :
    4 ≤ (repeatedTags K f d).card := by
  classical
  obtain ⟨k,broad,clean⟩ := cleanSixTags K ho pref five six
  have tiny : (localizedTags K f d k).card ≤ 1 := by
    by_contra! two
    have cap := twoTagsBoundSector K ho (c := d) (i := k) two
    have b := Finset.card_le_card broad
    omega
  have sub : tagged f d \ repeatedTags K f d ⊆ localizedTags K f d k := by
    intro y hy
    obtain ⟨yt,absent⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨s,sd,ys⟩ := tagBackupMem K ho pref (c := d) (p := y) yt
    have hit := (Finset.mem_inter.mp ((localizedMem.mp ys).2.1)).1
    rcases Finset.mem_union.mp sd with free | owned
    · exact (clean y yt s (Finset.mem_sdiff.mp free).1 hit) ▸ ys
    · obtain ⟨w,wu,ws⟩ := Finset.mem_image.mp owned
      exact (absent (memRepeated.mpr ⟨yt,w,wu,ws ▸ hit⟩)).elim
  have lo := (Finset.card_le_card sub).trans tiny
  have tags := (taggedCount ho d).trans five
  have count := Finset.card_sdiff_add_card_eq_card
    (show repeatedTags K f d ⊆ tagged f d from fun _ h => (memRepeated.mp h).1)
  omega

theorem eightWitnesses (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) {c} (six : (core K.A K.B (!c)).card = 6)
    (large : 8 ≤ (core K.A K.B c).card) :
    ∃ T ⊆ tagged f (!c), T.card = 3 ∧
    ∃ W ⊆ core K.A K.B c \ tagged f c, W.card = 3 ∧
    ∀ y ∈ T, ∃ w ∈ W, y ∈ vertices K.A K.B (f w) := by
  classical
  have four := fourRepeatOnSix K ho pref five six
  obtain ⟨T,sub,three⟩ := Finset.exists_subset_card_eq (show 3 ≤ (repeatedTags K f (!c)).card by omega)
  have choose (y : T) : ∃ w ∈ core K.A K.B c \ tagged f c, y.val ∈ vertices K.A K.B (f w) := by
    have r := (memRepeated.mp (sub y.property)).2
    simpa only [repeatedTagPred,Bool.not_not] using r
  let g (y : T) := (choose y).choose
  let Z := Finset.univ.image g
  have spec (y : T) : g y ∈ core K.A K.B c \ tagged f c ∧ y.val ∈ vertices K.A K.B (f (g y)) := (choose y).choose_spec
  have inc : Z ⊆ core K.A K.B c \ tagged f c := by
    intro w hw
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hw
    exact (spec y).1
  have zcap : Z.card ≤ T.card := Finset.card_image_le.trans_eq (by simp)
  have tags := (taggedCount ho c).trans five
  have rest := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref c)
  obtain ⟨W,zw,ws,sz⟩ := Finset.exists_subsuperset_card_eq inc (show Z.card ≤ 3 by omega) (by omega)
  refine ⟨T,fun y hy => (memRepeated.mp (sub hy)).1,three,W,ws,sz,?_⟩
  intro y hy
  let z : T := ⟨y,hy⟩
  exact ⟨g z,zw (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩),(spec z).2⟩

end Cached8101
#print axioms Cached8101.eightWitnesses
