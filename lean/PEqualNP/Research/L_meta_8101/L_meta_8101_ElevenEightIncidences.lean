import PEqualNP.Research.L_meta_8101.L_meta_8101_ElevenPencilPeer
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices near
theorem elevenEightMass (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (a : (core K.A K.B c).card=11) (b : (core K.A K.B (!c)).card=8)
    (L : ElevenLoads K f c) :
    (∑ p∈core K.A K.B c,(coreClients K f (!c) p).card) ≤ 15 := by
  classical
  let R := activePool K f c
  let P := pencilDestinations K f c
  let i (s) := (Split.incidences K f c s).card
  let n (s) := (Split.clients K f c s).card
  let E := P.erase L.idle
  have pr : P⊆R := Finset.filter_subset _ _
  have six := allAtLeastSix K ho pref
  have rest := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
  rw [taggedCount ho,b] at rest
  have few : (core K.A K.B (!c) \ tagged f (!c)).card≤2 := by omega
  have upper (s) (_ : s∈R) : n s≤3 := Split.clientsCapacity K ho c s
  have ni : n L.idle=0 := L.empty
  have ii : i L.idle=0 := by
    have eq := Finset.card_eq_zero.mp L.empty
    simp only [i,Split.incidences,eq,Finset.card_sigma,Finset.sum_empty]
  have per (s) (sm : s∈E) : i s+3*n s≤12 := by
    obtain ⟨ne,ps⟩ := Finset.mem_erase.mp sm
    have two := L.others s (pr ps) ne
    have three := upper s (pr ps)
    let C := Split.clients K f c s
    let Y := Split.targets K f c s
    have cs : C⊆sector K c s := fun _ h => (Finset.mem_filter.mp h).2.1
    have sum (h : Nat) (cap : ∀ p∈C,(Y p).card≤h) : i s≤n s*h := by
      change (C.sigma Y).card≤C.card*h
      rw [Finset.card_sigma]
      exact incidenceCap C _ h cap
    by_cases big : 3≤n s
    · have small (p) (pm : p∈C) : (Y p).card≤1 := by
        apply Split.targetsSmall
        have er := Finset.card_erase_add_one (cs pm)
        have le := Finset.card_le_card cs
        change 3≤C.card at big
        omega
      have := sum 1 small; omega
    · have exactN : n s=2 := by change 2≤n s at two; omega
      have tot := twoDefects R n 3 upper L.member (pr ps) ne
      have rs : R.card=5 := L.five
      have tight : (∑ t∈P,n t)≤(core K.A K.B c).card := by
        have le := Finset.sum_le_sum_of_subset_of_nonneg pr (f:=n) (fun _ _ _ => Nat.zero_le _)
        omega
      have small (p) (pm : p∈C) : (Y p).card≤3 := by
        have er := Finset.card_erase_add_one pm
        have count : C.card=2 := exactN
        obtain ⟨v,vm⟩ := Finset.card_pos.mp (show 0<(C.erase p).card by omega)
        obtain ⟨vp,vc⟩ := Finset.mem_erase.mp vm
        have uq := Split.uniqueOfNoSurplus K ho pref tight (Finset.mem_filter.mp vc).1
        have back := Split.allOnUniqueLane K ho pref (Split.memLanes.mpr ⟨ps,vc⟩) uq
        apply widePeerBound K ho pref L few vp.symm (Finset.filter_subset _ _ : Y p ⊆ coreClients K f (!c) p)
        · intro q qm
          exact near_mem.mpr (near_mem.mp ((Finset.mem_filter.mp qm).2 (Finset.mem_erase.mpr ⟨vp,cs vc⟩))).symm
        · intro q qm
          exact near_mem.mpr (near_mem.mp ((Finset.mem_filter.mp (back qm)).2 (Finset.mem_erase.mpr ⟨vp.symm,cs pm⟩))).symm
      have := sum 3 small; omega
  have ep : E⊆R.erase L.idle := fun _ h => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1,pr (Finset.mem_erase.mp h).2⟩
  have er := Finset.card_erase_add_one L.member
  have e4 : E.card≤4 := (Finset.card_le_card ep).trans (by have := L.five; change (activePool K f c).card=5 at this; change ((activePool K f c).erase _).card≤4; omega)
  have mass := (liftedDemand K ho pref c (Finset.Subset.rfl : P⊆P)).2
  have need := (liftedDemand K ho pref c (Finset.Subset.rfl : P⊆P)).1
  change _ ≤ ∑s∈P,i s at mass
  change _ ≤ ∑s∈P,n s at need
  have ie : (∑s∈E,i s)=(∑s∈P,i s) := Finset.sum_erase P ii
  have nn : (∑s∈E,n s)=(∑s∈P,n s) := Finset.sum_erase P ni
  have sum := Finset.sum_le_sum per
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,smul_eq_mul] at sum
  omega

theorem noEightElevenEight (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (eight : (paired f).card=8)
    {c} (a : (core K.A K.B c).card=11) (b : (core K.A K.B (!c)).card=8) : False := by
  obtain ⟨L⟩ := elevenEightLoads K ho pref a b
  have same := Finset.eq_of_subset_of_card_le (taggedInCore ho pref (!c)) (by rw [taggedCount ho,eight,b])
  have low := Split.demandLower K ho pref (!c) 1 (fun p pm => taggedBackupRequired K ho pref tight (by omega) b L (same.symm ▸ pm))
  simp only [Bool.not_not] at low
  have hi := elevenEightMass K ho pref a b L
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.elevenEightMass
#print axioms Cached8101.Restricted.noEightElevenEight
