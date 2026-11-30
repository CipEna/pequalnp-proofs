import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveSharedSmallSide
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)

private theorem monoUnion {α β : Type} [DecidableEq β] {P Q : Finset α} (L : α → Finset β)
    (sub : P ⊆ Q) : P.biUnion L ⊆ Q.biUnion L := by
  intro p hp
  obtain ⟨i,ip,hit⟩ := Finset.mem_biUnion.mp hp
  exact Finset.mem_biUnion.mpr ⟨i,sub ip,hit⟩

theorem liftedDemand (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c : Bool)
    {R : Finset (OperandId 20)} (inc : pencilDestinations K f c ⊆ R) :
    (core K.A K.B c).card ≤ ∑ s ∈ R, (Split.clients K f c s).card ∧
    (∑ p ∈ core K.A K.B c, (coreClients K f (!c) p).card) ≤ ∑ s ∈ R, (Split.incidences K f c s).card := by
  have m := (Finset.card_le_card ((Split.allTargetsRoute K ho pref c).trans
    (monoUnion (Split.incidences K f c) inc))).trans Finset.card_biUnion_le
  rw [Finset.card_sigma] at m
  exact ⟨(Finset.card_le_card ((Split.routedCover K ho pref c).trans
    (monoUnion (Split.clients K f c) inc))).trans Finset.card_biUnion_le,m⟩

theorem activeSix (K : Candidate) (f : V → OperandId 20) (c s)
    (pos : 0 < (Split.clients K f c s).card) : (sector K c s).card ≤ 6 := by
  classical
  obtain ⟨p,hp⟩ := Finset.card_pos.mp pos
  obtain ⟨ps,_,_,_,loc⟩ := (show Split.routes K f c s p from (Finset.mem_filter.mp hp).2)
  have le := (Finset.card_le_card loc).trans_eq (nearFive _)
  have er := Finset.card_erase_add_one ps
  omega

theorem allFreeActive (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    (c : Bool) (large : 7 ≤ (core K.A K.B c).card)
    (act : ∀ s ∈ freeFor K f c, 0 < (Split.clients K f c s).card) : Split.Omissions K f (!c) := by
  have two : 2 ≤ (pureSigns K f c).card := by
    by_contra! tiny
    have pos := Finset.card_pos.mpr (pureNonempty K ho pref five c)
    obtain ⟨j,single⟩ := Finset.card_eq_one.mp (show (pureSigns K f c).card = 1 by omega)
    have jp : j ∈ pureSigns K f c := single ▸ Finset.mem_singleton_self j
    have sub : core K.A K.B c ⊆ sector K c j := by
      intro p pd
      obtain ⟨s,sp,_,hit⟩ := corePureSign K ho pd
      exact (Finset.mem_singleton.mp (single ▸ sp)) ▸ hit
    have b := (Finset.card_le_card sub).trans (activeSix K f c j (act j (pureSubsetFree jp)))
    omega
  have total : (unusedSigns f).card + 2 = (paired f).card := sharedUnusedCount ho
  have parts := freePartition K f (!c)
  simp only [Bool.not_not] at parts
  obtain ⟨j,jp⟩ := pureNonempty K ho pref five (!c)
  have pos := Finset.card_pos.mpr (show (freeFor K f (!c)).Nonempty from ⟨j,pureSubsetFree jp⟩)
  obtain ⟨s,one⟩ := Finset.card_eq_one.mp (show (freeFor K f (!c)).card = 1 by omega)
  exact Split.omissions K ho pref one

theorem largeSectorTargets (K : Candidate) (f : V → OperandId 20) (c s)
    (large : 3 ≤ (sector K c s).card) : (Split.incidences K f c s).card ≤ (Split.clients K f c s).card := by
  classical
  have per (p) (hp : p ∈ Split.clients K f c s) : (Split.targets K f c s p).card ≤ 1 := by
    have er := Finset.card_erase_add_one (show p ∈ sector K c s from (Finset.mem_filter.mp hp).2.1)
    exact Split.targetsSmall K f c s p (by omega)
  have sum := Finset.sum_le_sum per
  simpa only [Split.incidences,Finset.card_sigma,Finset.sum_const,smul_eq_mul,Nat.mul_one] using sum

theorem saturatedFour {α : Type} [DecidableEq α] {R : Finset α} {L : α → Nat}
    (width : R.card ≤ 4) (cap : ∀ s ∈ R, L s ≤ 3) (load : 10 ≤ ∑ s ∈ R, L s)
    {h} (hr : h ∈ R) (one : L h ≤ 1) :
    (∑ s ∈ R, L s) = 10 ∧ L h = 1 ∧ ∀ s ∈ R.erase h, L s = 3 := by
  have bound (T : Finset α) (sub : T ⊆ R) : (∑ s ∈ T, L s) ≤ T.card * 3 := by
    simpa using Finset.sum_le_sum (fun s (hs : s ∈ T) => cap s (sub hs))
  have n := Finset.card_erase_add_one hr
  have z := Finset.sum_erase_add R L hr
  have lim := bound (R.erase h) (Finset.erase_subset _ _)
  refine ⟨by omega,by omega,?_⟩
  intro s hs
  have e := Finset.card_erase_add_one hs
  have b := bound ((R.erase h).erase s) ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have eq := Finset.sum_erase_add (R.erase h) L hs
  have high := cap s (Finset.mem_erase.mp hs).2
  omega

end Cached8101.Restricted
#print axioms Cached8101.Restricted.allFreeActive
