import PEqualNP.Research.L_meta_8101.L_meta_8101_FourIndexedOwners
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices near

theorem eightOwnedBudget (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c} (om : Split.Omissions K f (!c)) (eight : (core K.A K.B (!c)).card = 8) :
    (unpairedCoreSigns K f c).card ≤ 3 ∧
      (∑ s ∈ unpairedCoreSigns K f c, (Split.clients K f c s).card) ≤ 7 := by
  classical
  let U := unpairedCoreSigns K f c
  let n (s) := (Split.clients K f c s).card
  let H := U.filter fun s => 3 ≤ n s
  let Z := (core K.A K.B (!c)).filter fun w => 3 ≤ n (f w)
  have tc := (taggedCount ho (!c)).trans five
  have e := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
  have uc : U.card ≤ 3 := Finset.card_image_le.trans (by omega)
  have sub : H ⊆ Z.image f := by
    intro s sh
    obtain ⟨su,h⟩ := Finset.mem_filter.mp sh
    obtain ⟨w,wu,ws⟩ := Finset.mem_image.mp su
    exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp wu).1,ws ▸ h⟩,ws⟩
  have hc : H.card ≤ 1 := (Finset.card_le_card sub).trans (Finset.card_image_le.trans (atMostOneTripleOwner K ho pref five om eight.ge))
  have inc : H ⊆ U := Finset.filter_subset _ _
  have a := incidenceCap H n 3 (fun s _ => Split.clientsCapacity K ho c s)
  have b := incidenceCap (U \ H) n 2 (fun s hs => by
    obtain ⟨su,no⟩ := Finset.mem_sdiff.mp hs
    by_contra! large
    exact no (Finset.mem_filter.mpr ⟨su,by omega⟩))
  have z := Finset.sum_sdiff inc (f := n)
  have k := Finset.card_sdiff_add_card_eq_card inc
  exact ⟨uc,by change (∑ s ∈ U, n s) ≤ 7; omega⟩

theorem noIndexedOnTriple (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c s} (om : Split.Omissions K f (!c)) (eight : (core K.A K.B (!c)).card = 8)
    (large : 4 ≤ (sector K c s).card) (triple : 3 ≤ (Split.clients K f c s).card) :
    Split.incidences K f c s = ∅ := by
  classical
  obtain ⟨a,_,line⟩ := (Split.twoClientShape K f c s (by omega)).resolve_left (by omega)
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨p,y⟩ hit
  obtain ⟨pc,yt⟩ := Finset.mem_sigma.mp hit
  obtain ⟨owned,sub⟩ := Finset.mem_filter.mp yt
  have yd : y ∈ core K.A K.B (!c) := (Finset.mem_filter.mp owned).1
  have eq : a = y := by
    by_contra diff
    have cut : (sector K c s).erase p ⊆ near a ∩ near y := fun q hq => Finset.mem_inter.mpr ⟨line (Finset.mem_erase.mp hq).2,sub hq⟩
    have bound := (Finset.card_le_card cut).trans (commonSmall a y diff)
    have er := Finset.card_erase_add_one (show p ∈ sector K c s from (Finset.mem_filter.mp pc).2.1)
    omega
  have tf := (taggedCount ho (!c)).trans five
  have bound := twoOnCorePencilEight K ho pref om tf.ge eight.ge yd (eq ▸ line)
  omega

theorem freeSectorFloor (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c s} (ten : (core K.A K.B c).card = 10) (sf : s ∈ freeFor K f c)
    (active : ∀ t ∈ (freeFor K f c).erase s, 0 < (Split.clients K f c t).card) :
    4 ≤ (sector K c s).card := by
  classical
  let F := freeFor K f c
  have width : F.card ≤ 2 := fiveFreeWidth K ho pref five c
  have er := Finset.card_erase_add_one sf
  have small := Finset.card_biUnion_le_card_mul (F.erase s) (sector K c) 6 (fun t ht => activeSix K f c t (active t ht))
  have cover := Finset.card_le_card (coreInFree K ho c)
  have split : F.biUnion (sector K c) = sector K c s ∪ (F.erase s).biUnion (sector K c) := by
    conv_lhs => rw [← Finset.insert_erase (show s ∈ F from sf),Finset.biUnion_insert]
  change (core K.A K.B c).card ≤ (F.biUnion (sector K c)).card at cover
  rw [split,ten] at cover
  have b := Finset.card_union_le (sector K c s) ((F.erase s).biUnion (sector K c))
  change (F.erase s).card + 1 = F.card at er
  omega

theorem survivingClients (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c s}
    (dead : Split.incidences K f c s = ∅) :
    indexedOwners K f c ⊆ ((freeFor K f c).erase s ∪ unpairedCoreSigns K f c).biUnion (Split.clients K f c) := by
  classical
  intro p pp
  obtain ⟨pd,y,yt⟩ := Finset.mem_filter.mp pp
  have see := Split.allTargetsRoute K ho pref c (Finset.mem_sigma.mpr ⟨pd,yt⟩ : Sigma.mk p y ∈ _)
  obtain ⟨j,jd,member⟩ := Finset.mem_biUnion.mp see
  have js : j ≠ s := fun eq => Finset.notMem_empty (Sigma.mk p y : Σ _ : V, V) (dead ▸ (show Sigma.mk p y ∈ Split.incidences K f c s from eq ▸ member))
  have ok := (Finset.mem_filter.mp jd).1
  exact Finset.mem_biUnion.mpr ⟨j,(Finset.mem_union.mp ok).elim
    (fun jf => Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨js,jf⟩)) (Finset.mem_union_right _),(Finset.mem_sigma.mp member).1⟩

theorem freeAtMostThree (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c} (om : Split.Omissions K f (!c)) (eight : (core K.A K.B (!c)).card = 8) (ten : (core K.A K.B c).card = 10)
    (nineHits : 9 ≤ (indexedOwners K f c).card) : ∑ s ∈ freeFor K f c, (Split.clients K f c s).card ≤ 3 := by
  classical
  let F := freeFor K f c
  let U := unpairedCoreSigns K f c
  let n (s) := (Split.clients K f c s).card
  have fw : F.card ≤ 2 := fiveFreeWidth K ho pref five c
  have cap (s) : n s ≤ 3 := Split.clientsCapacity K ho c s
  obtain ⟨h,hf,hlo⟩ : ∃ h ∈ F, n h ≤ 1 := by
    by_contra! many
    have le := (Finset.card_le_card (coreInFree K ho c)).trans (Split.twoClientUnionSize K f c F many)
    omega
  by_contra! high
  change 3 < ∑ s ∈ F, n s at high
  have er := Finset.card_erase_add_one hf
  have rem := Finset.sum_erase_add F n hf
  obtain ⟨s,hs,hi⟩ : ∃ s ∈ F.erase h, 3 ≤ n s := by
    by_contra! low
    have bound := incidenceCap (F.erase h) n 2 (fun t ht => by have := low t ht; omega)
    omega
  have sf := (Finset.mem_erase.mp hs).2
  have sh := (Finset.mem_erase.mp hs).1
  have single : F.erase s = {h} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨Finset.mem_erase.mpr ⟨sh.symm,hf⟩,?_⟩
    intro j hj
    have size := Finset.card_erase_add_one sf
    exact Finset.card_le_one.mp (by omega : (F.erase s).card ≤ 1) j hj h (Finset.mem_erase.mpr ⟨sh.symm,hf⟩)
  have active : 0 < n h := by
    have total := Finset.sum_erase_add F n sf
    rw [single,Finset.sum_singleton] at total
    have := cap s
    omega
  have large := freeSectorFloor K ho pref five ten sf (fun t ht => by
    have e := Finset.mem_singleton.mp (single ▸ ht)
    exact e ▸ active)
  have dead := noIndexedOnTriple K ho pref five om eight large hi
  have cov := survivingClients K ho pref dead
  have bound := (Finset.card_le_card cov).trans Finset.card_biUnion_le
  have dis : Disjoint (F.erase s) U := (freeOwnedDisjoint K f c).mono_left (Finset.erase_subset _ _)
  change (indexedOwners K f c).card ≤ ∑ t ∈ F.erase s ∪ U, n t at bound
  rw [Finset.sum_union dis,single,Finset.sum_singleton] at bound
  have ub := (eightOwnedBudget K ho pref five om eight).2
  change (∑ s ∈ U, n s) ≤ 7 at ub
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.freeAtMostThree

