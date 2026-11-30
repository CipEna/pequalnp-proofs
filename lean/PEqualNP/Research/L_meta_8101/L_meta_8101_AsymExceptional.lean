import PEqualNP.Research.L_meta_8101.L_meta_8101_LargeNeedsTwoMixed
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices

theorem smallMixedWidth (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c k h} (fr : Frame K f (!c) k h) (small : (core K.A K.B c).card = 8)
    (big : 9 ≤ (core K.A K.B (!c)).card) : (sector K c h).card ≤ 1 := by
  by_contra! wide
  have two : 2 ≤ (sector K (!(!c)) h).card := by rw [Bool.not_not]; omega
  have broad := broadOfMixed K ho fr (Finset.card_pos.mp (by omega : 0 < (sector K (!(!c)) h).card))
  have lower := largeNeedsTwoMixed K ho pref five broad big (by simpa only [Bool.not_not] using small)
  have upper := mixedMeetsAtMostOne K ho pref five broad big two
  omega

theorem smallTagOutside (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c k h} (fr : Frame K f (!c) k h) (small : (core K.A K.B c).card = 8)
    (big : 9 ≤ (core K.A K.B (!c)).card) {p} (pt : p ∈ tagged f c) : p ∉ vertices K.A K.B h := by
  intro ph
  have width := smallMixedWidth K ho pref five fr small big
  have pc := mem_sameColor.mp (Finset.mem_filter.mp pt).1
  have mem : p ∈ sector K c h := Finset.mem_inter.mpr ⟨ph,mem_sameColor.mpr pc⟩
  apply fiveTagCannotOwnUnused K ho pref five pt (memUnused.mp fr.hu)
  exact ⟨ph,fun q qh qc => Finset.card_le_one.mp width _ (Finset.mem_inter.mpr ⟨qh,mem_sameColor.mpr (qc.trans pc)⟩) _ mem⟩

/-- An exceptional point with at most one backup can serve only one opposite
vertex when seven ordinary points remain and the mixed label has two targets. -/
theorem twoTargetsThin (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c j h p D} (broad : Broad K f c j h) (pd : p ∈ core K.A K.B c)
    (ph : p ∈ vertices K.A K.B h) (two : 2 ≤ (sector K (!c) h).card)
    (clean : Clean K f c D) (out : p ∉ D) (seven : 7 ≤ D.card) :
    (sector K (!c) (f p)).card ≤ 1 := by
  classical
  obtain ⟨a,ah,b,bh,ab⟩ := Finset.one_lt_card.mp two
  let E := near a ∩ near b
  let F := backupsOf K f c p
  let R := (D \ E) \ F.biUnion near
  have ec : E.card ≤ 1 := commonSmall a b ab
  have fc : F.card ≤ 1 := onlyOneBackup K ho broad pd ph
  have cap := meetUnionCap D F 4 (fun w _ => corePencilsAtMostFour K ho pref c clean.sub clean.rows clean.tags w)
  have de := Finset.card_le_card_sdiff_add_card (s := D) (t := E)
  have dr := Finset.card_sdiff_add_card_inter (D \ E) (F.biUnion near)
  have lim : ((D \ E) ∩ F.biUnion near).card ≤ (D ∩ F.biUnion near).card :=
    Finset.card_le_card (Finset.inter_subset_inter Finset.sdiff_subset Finset.Subset.rfl)
  have sub : R ⊆ D := Finset.sdiff_subset.trans Finset.sdiff_subset
  obtain ⟨q,qr,t,tr,qt⟩ := Finset.one_lt_card.mp (show 1 < R.card by dsimp only [R]; omega)
  have row : Row K f c R p := by
    apply rowOfBroad K ho pref broad (sub.trans clean.sub) pd
    intro u ur _ all
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp ur).2).1).2
      (Finset.mem_inter.mpr ⟨near_mem.mpr (all a ah).symm,near_mem.mpr (all b bh).symm⟩)
  obtain ⟨X,hx,_,att,uses⟩ := row
  have line (v) (vr : v ∈ R) : sector K (!c) (f p) ⊆ near v := by
    have vp : v ≠ p := fun e => out (e ▸ sub vr)
    have own := (uses v (Finset.mem_erase.mpr ⟨vp,vr⟩)).resolve_right (fun ⟨w,wx,vw,_⟩ =>
      (Finset.mem_sdiff.mp vr).2 (Finset.mem_biUnion.mpr ⟨w,Finset.mem_filter.mpr ⟨hx wx,att w wx⟩,vw⟩))
    exact fun y hy => near_mem.mpr (own y (Finset.mem_inter.mp hy).1 (mem_sameColor.mp (Finset.mem_inter.mp hy).2))
  have sub' : sector K (!c) (f p) ⊆ near q ∩ near t := fun y hy => Finset.mem_inter.mpr ⟨line q qr hy,line t tr hy⟩
  exact (Finset.card_le_card sub').trans (commonSmall q t qt)

theorem smallExceptionalThin (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c j k h} (fr : Frame K f c j h) (fo : Frame K f (!c) k h)
    (small : (core K.A K.B c).card = 8) (big : 9 ≤ (core K.A K.B (!c)).card)
    {p} (pd : p ∈ core K.A K.B c) (ph : p ∈ vertices K.A K.B h) :
    (sector K (!c) (f p)).card ≤ 1 := by
  classical
  have ps : p ∈ sector K c h := Finset.mem_inter.mpr ⟨ph,mem_sameColor.mpr (coreMem.mp pd).1⟩
  have bo := broadOfMixed K ho fo (by simpa only [Bool.not_not] using (show (sector K c h).Nonempty from ⟨p,ps⟩))
  have two := largeNeedsTwoMixed K ho pref five bo big (by simpa only [Bool.not_not] using small)
  have sub : core K.A K.B (!c) ∩ vertices K.A K.B h ⊆ sector K (!c) h := fun v hv =>
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).2,mem_sameColor.mpr (coreMem.mp (Finset.mem_inter.mp hv).1).1⟩
  have width := two.trans (Finset.card_le_card sub)
  have broad := broadOfMixed K ho fr (Finset.card_pos.mp (by omega : 0 < (sector K (!c) h).card))
  have one := smallMixedWidth K ho pref five fo small big
  have clean := cleanErase K ho pref five broad (p := p) (fun q qd qh =>
    Finset.card_le_one.mp one _ (Finset.mem_inter.mpr ⟨qh,mem_sameColor.mpr (coreMem.mp qd).1⟩) _ ps)
  exact twoTargetsThin K ho pref broad pd ph width clean (Finset.notMem_erase _ _) (by rw [Finset.card_erase_of_mem pd,small])
end Cached8101.Restricted
#print axioms Cached8101.Restricted.smallExceptionalThin
#print axioms Cached8101.Restricted.smallTagOutside

