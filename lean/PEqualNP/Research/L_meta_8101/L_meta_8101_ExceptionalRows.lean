import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveFreeFrame
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)

structure Clean (K : Candidate) (f : V → OperandId 20) (c : Bool) (D : Finset V) : Prop where
  sub : D ⊆ core K.A K.B c
  rows : ∀ p ∈ D, Row K f c D p
  tags : 4 ≤ (D ∩ tagged f c).card

theorem cleanErase (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) {c j h} (broad : Broad K f c j h) {p}
    (sole : ∀ q ∈ core K.A K.B c, q ∈ vertices K.A K.B h → q = p) :
    Clean K f c ((core K.A K.B c).erase p) := by
  classical
  let D := (core K.A K.B c).erase p
  have sub : D ⊆ core K.A K.B c := Finset.erase_subset _ _
  refine ⟨sub,fun q hq => outsideRows K ho pref broad sub (sub hq)
    (fun hit => (Finset.mem_erase.mp hq).1 (sole q (sub hq) hit)),?_⟩
  have inc : (tagged f c).erase p ⊆ D ∩ tagged f c := by
    intro v hv
    obtain ⟨vp,vt⟩ := Finset.mem_erase.mp hv
    exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨vp,taggedInCore ho pref c vt⟩,vt⟩
  have le := Finset.card_le_card inc
  have n := (taggedCount ho c).trans five
  change 4 ≤ (D ∩ tagged f c).card
  rw [Finset.card_erase_eq_ite] at le
  split at le <;> omega

theorem extraPencil (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c D} (clean : Clean K f c D) {p} (pd : p ∈ D) (nine : 9 ≤ D.card) :
    ∃ q, sector K (!c) (f p) ⊆ near q := by
  classical
  obtain ⟨X,hx,width,_,uses⟩ := clean.rows p pd
  let S := X.biUnion near
  have cap := sevenFromBackups K ho pref c clean.sub clean.rows clean.tags hx width
  change (D ∩ S).card ≤ 7 at cap
  have sum := Finset.card_sdiff_add_card_inter D S
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < ((D \ S).erase p).card by
    rw [Finset.card_erase_eq_ite]; split <;> omega)
  obtain ⟨qp,h⟩ := Finset.mem_erase.mp hq
  obtain ⟨qd,out⟩ := Finset.mem_sdiff.mp h
  have line := (uses q (Finset.mem_erase.mpr ⟨qp,qd⟩)).resolve_right
    (fun ⟨w,wx,qw,_⟩ => out (Finset.mem_biUnion.mpr ⟨w,wx,qw⟩))
  exact ⟨q,fun y hy => near_mem.mpr (line y (Finset.mem_inter.mp hy).1 (mem_sameColor.mp (Finset.mem_inter.mp hy).2))⟩

theorem extraThin (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c D} (clean : Clean K f c D) {p} (pd : p ∈ D) (ten : 10 ≤ D.card) :
    (sector K (!c) (f p)).card ≤ 1 := by
  classical
  obtain ⟨X,hx,width,_,omitOne⟩ := clean.rows p pd
  let Z := X.biUnion near
  have cap := sevenFromBackups K ho pref c clean.sub clean.rows clean.tags hx width
  change (D ∩ Z).card ≤ 7 at cap
  have rem := Finset.card_sdiff_add_card_inter D Z
  obtain ⟨q,qh,r,rh,qr⟩ := Finset.one_lt_card.mp (show 1 < ((D \ Z).erase p).card by
    rw [Finset.card_erase_eq_ite]; split <;> omega)
  have belongs (v) (hv : v ∈ (D \ Z).erase p) : sector K (!c) (f p) ⊆ near v := by
    obtain ⟨vp,hv⟩ := Finset.mem_erase.mp hv
    obtain ⟨vd,vs⟩ := Finset.mem_sdiff.mp hv
    have all := (omitOne v (Finset.mem_erase.mpr ⟨vp,vd⟩)).resolve_right (fun ⟨w,wx,vw,_⟩ => vs (Finset.mem_biUnion.mpr ⟨w,wx,vw⟩))
    exact fun y hy => near_mem.mpr (all y (Finset.mem_inter.mp hy).1 (mem_sameColor.mp (Finset.mem_inter.mp hy).2))
  have sub : sector K (!c) (f p) ⊆ near q ∩ near r := fun y hy => Finset.mem_inter.mpr ⟨belongs q qh hy,belongs r rh hy⟩
  exact (Finset.card_le_card sub).trans (commonSmall q r qr)

theorem exceptionalThin (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c j h} (broad : Broad K f c j h) {p} (pd : p ∈ core K.A K.B c)
    (hit : p ∈ vertices K.A K.B h) {y} (yh : y ∈ sector K (!c) h)
    {D : Finset V} (clean : Clean K f c D) (out : p ∉ D) (nine : 9 ≤ D.card) :
    (sector K (!c) (f p)).card ≤ 1 := by
  classical
  let F := backupsOf K f c p
  let Z := insert y F
  have cap : F.card ≤ 1 := onlyOneBackup K ho broad pd hit
  have zcap : Z.card ≤ 2 := (Finset.card_insert_le y F).trans (by omega)
  have bound := nineArbitraryPair K ho pref clean.sub clean.rows clean.tags nine zcap
  let R := D \ Z.biUnion near
  have sum := Finset.card_sdiff_add_card_inter D (Z.biUnion near)
  obtain ⟨q,qr,t,tr,qt⟩ := Finset.one_lt_card.mp (show 1 < R.card by dsimp only [R]; omega)
  have localize (v) (vr : v ∈ R) : sector K (!c) (f p) ⊆ near v := by
    obtain ⟨vd,avoid⟩ := Finset.mem_sdiff.mp vr
    have vp : v ≠ p := fun e => out (e ▸ vd)
    have ds : R ⊆ core K.A K.B c := Finset.sdiff_subset.trans clean.sub
    have row : Row K f c R p := rowOfBroad K ho pref broad ds pd (by
      intro u hu _ all
      exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hu).2).2
        (Finset.mem_biUnion.mpr ⟨y,Finset.mem_insert_self _ _,near_mem.mpr (all y yh).symm⟩))
    obtain ⟨X,hx,_,att,uses⟩ := row
    have own := (uses v (Finset.mem_erase.mpr ⟨vp,vr⟩)).resolve_right (fun ⟨w,wx,vw,_⟩ => by
      have wf : w ∈ F := Finset.mem_filter.mpr ⟨hx wx,att w wx⟩
      exact avoid (Finset.mem_biUnion.mpr ⟨w,Finset.mem_insert_of_mem wf,vw⟩))
    exact fun z hz => near_mem.mpr (own z (Finset.mem_inter.mp hz).1 (mem_sameColor.mp (Finset.mem_inter.mp hz).2))
  have sub : sector K (!c) (f p) ⊆ near q ∩ near t := fun z hz => Finset.mem_inter.mpr ⟨localize q qr hz,localize t tr hz⟩
  exact (Finset.card_le_card sub).trans (commonSmall q t qt)

end Cached8101.Restricted
#print axioms Cached8101.Restricted.exceptionalThin
