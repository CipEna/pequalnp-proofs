import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveTagCoreFloor
import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveOwnerExchange
namespace Cached8101
open SixCore (core coreMem taggedInCore)

theorem onePureInSixSix (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (sizes : ∀ c, (core K.A K.B c).card = 6) (c : Bool) :
    ∃ j, pureSigns K f c = {j} ∧ core K.A K.B c ⊆ sector K c j := by
  have partition := freePartition K f (!c)
  simp only [Bool.not_not] at partition
  have card : (unusedSigns f).card + 2 = (paired f).card := sharedUnusedCount ho
  have two : 2 ≤ (freeFor K f (!c)).card := by
    by_contra! one
    have b := splitRequiresSeven K ho pref five (c := !c) (by omega)
    rw [sizes] at b
    omega
  have cap := fiveFreeWidth K ho pref five (!c)
  obtain ⟨j,eq⟩ := Finset.card_eq_one.mp (show (pureSigns K f c).card = 1 by omega)
  refine ⟨j,eq,?_⟩
  intro p hp
  obtain ⟨i,hi,_,ps⟩ := corePureSign K ho (c := c) (p := p) hp
  rw [eq,Finset.mem_singleton] at hi
  exact hi ▸ ps

theorem sixExtraCount (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (sizes : ∀ c, (core K.A K.B c).card = 6) (c : Bool) :
    (unpairedCoreSigns K f c).card = 1 := by
  have count := (taggedCount ho (!c)).trans five
  have diff := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
  obtain ⟨w,eq⟩ := Finset.card_eq_one.mp (show (core K.A K.B (!c) \ tagged f (!c)).card = 1 by rw [sizes] at diff; omega)
  simp [unpairedCoreSigns,eq]

/-- With one broad pure sign and one unpaired opposite owner, some tag must
use the third unowned sign as a localized backup. -/
theorem thirdHasTag (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (sizes : ∀ c, (core K.A K.B c).card = 6)
    {c j h} (free : freeFor K f c = {j,h}) (broad : core K.A K.B c ⊆ sector K c j) :
    ∃ p ∈ tagged f c, p ∈ sector K c h := by
  classical
  by_contra! none
  let L := localizedTags K f c
  have empty : L h = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun p hp =>
    none p (localizedMem.mp hp).1 ((localizedMem.mp hp).2.1))
  have cap : (L j).card ≤ 1 := by
    by_contra! wide
    have small := twoTagsBoundSector K ho (c := c) (i := j) wide
    have b := Finset.card_le_card broad
    rw [sizes] at b
    omega
  have dest := allTagBackups K ho pref c
  rw [Finset.union_biUnion,free,Finset.biUnion_insert,Finset.singleton_biUnion] at dest
  change tagged f c ⊆ (L j ∪ L h) ∪ (unpairedCoreSigns K f c).biUnion L at dest
  rw [empty,Finset.union_empty] at dest
  have total := (Finset.card_le_card dest).trans (Finset.card_union_le _ _)
  have extras := Finset.card_biUnion_le_card_mul (unpairedCoreSigns K f c) L 3 (fun i _ => threeTagCapacity K ho c i)
  rw [sixExtraCount K ho pref five sizes c] at extras
  have ct := (taggedCount ho c).trans five
  omega

theorem thirdHasTwo (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (sizes : ∀ c, (core K.A K.B c).card = 6)
    {c j h} (free : freeFor K f c = {j,h}) (broad : core K.A K.B c ⊆ sector K c j) :
    2 ≤ (sector K c h).card := by
  by_contra! one
  obtain ⟨p,pt,ps⟩ := thirdHasTag K ho pref five sizes free broad
  have un : h ∈ unusedSigns f := (Finset.mem_sdiff.mp (show h ∈ freeFor K f c by rw [free]; simp)).1
  apply fiveTagCannotOwnUnused K ho pref five pt (memUnused.mp un)
  refine ⟨(Finset.mem_inter.mp ps).1,?_⟩
  intro q qh qc
  have pc := mem_sameColor.mp (Finset.mem_filter.mp pt).1
  exact Finset.card_le_one.mp (by omega : (sector K c h).card ≤ 1) q
    (Finset.mem_inter.mpr ⟨qh,mem_sameColor.mpr (qc.trans pc)⟩) p ps

theorem sixSixSigns (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (sizes : ∀ c, (core K.A K.B c).card = 6) (c : Bool) :
    ∃ j h, freeFor K f c = {j,h} ∧ core K.A K.B c ⊆ sector K c j ∧ 2 ≤ (sector K (!c) h).card := by
  classical
  obtain ⟨j,jpure,jb⟩ := onePureInSixSix K ho pref five sizes c
  obtain ⟨k,kpure,kb⟩ := onePureInSixSix K ho pref five sizes (!c)
  let U := unusedSigns f
  have jp : j ∈ pureSigns K f c := jpure ▸ Finset.mem_singleton_self j
  have kp : k ∈ pureSigns K f (!c) := kpure ▸ Finset.mem_singleton_self k
  have ju : j ∈ U := (Finset.mem_filter.mp jp).1
  have ku : k ∈ U := (Finset.mem_filter.mp kp).1
  have jk : j ≠ k := fun e => (Finset.mem_sdiff.mp (pureSubsetFree jp)).2 (e ▸ kp)
  have count : U.card + 2 = (paired f).card := sharedUnusedCount ho
  have k' := Finset.card_erase_add_one ku
  have j' := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨jk,ju⟩ : j ∈ U.erase k)
  obtain ⟨h,hh⟩ := Finset.card_eq_one.mp (show ((U.erase k).erase j).card = 1 by omega)
  have ek : U.erase k = {j,h} := by
    have e := Finset.insert_erase (Finset.mem_erase.mpr ⟨jk,ju⟩ : j ∈ U.erase k)
    rw [hh] at e
    exact e.symm
  have full : U = {k,j,h} := by
    have e := Finset.insert_erase ku
    rw [ek] at e
    exact e.symm
  have hj : h ≠ j := (Finset.mem_erase.mp (hh ▸ Finset.mem_singleton_self h)).1
  have F : freeFor K f c = {j,h} := by simpa [freeFor,kpure,Finset.sdiff_singleton_eq_erase,U] using ek
  have G : freeFor K f (!c) = {k,h} := by
    change U \ pureSigns K f (!(!c)) = _
    simp [full,Bool.not_not,jpure,Finset.sdiff_singleton_eq_erase,Finset.erase_insert_of_ne jk.symm,hj.symm]
  exact ⟨j,h,F,jb,thirdHasTwo K ho pref five sizes G kb⟩

end Cached8101
#print axioms Cached8101.sixSixSigns
