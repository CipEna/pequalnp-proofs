import PEqualNP.Research.L_meta_8101.L_meta_8101_ElevenFreeRoutes
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
theorem variableDemand (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (c : Bool) (r : V → Nat) (demand : ∀ p ∈ core K.A K.B c, r p ≤ (backupsOf K f c p).card) :
    (paired f).card + (∑ p ∈ core K.A K.B c, r p) ≤
      ∑ w ∈ core K.A K.B (!c), (coreClients K f c w).card := by
  classical
  let U := extraOwners K f (!c)
  let T := tagged f (!c)
  let C := coreClients K f c
  have cap : (∑ p ∈ core K.A K.B c, r p) ≤ ∑ w ∈ U, (C w).card := calc
    _ ≤ ∑ p ∈ core K.A K.B c, (backupsOf K f c p).card := Finset.sum_le_sum demand
    _ = ∑ w ∈ U, (C w).card := by
      simp only [U,C,coreClients,backupsOf,Finset.card_eq_sum_ones,Finset.sum_filter]
      exact Finset.sum_comm
  have tagHit (w) (hw : w ∈ T) : 1 ≤ (C w).card := by
    obtain ⟨p,pc,eq,_⟩ := tagPartner ho hw
    simp only [Bool.not_not] at pc
    have pt : p ∈ tagged f c := Finset.mem_filter.mpr ⟨mem_sameColor.mpr pc,eq ▸ (Finset.mem_filter.mp hw).2⟩
    exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨taggedInCore ho pref c pt,eq ▸ (ho p).1⟩⟩
  have tcap : T.card ≤ ∑ w ∈ T, (C w).card := by
    simpa using (Finset.sum_le_sum (s := T) (f := fun _ => 1) tagHit)
  have both := Finset.sum_sdiff (taggedInCore ho pref (!c)) (f := fun w => (C w).card)
  change (∑ w ∈ U, (C w).card) + (∑ w ∈ T, (C w).card) = _ at both
  change _ ≤ ∑ w ∈ core K.A K.B (!c), (C w).card
  have tags : T.card = (paired f).card := taggedCount ho (!c)
  omega
theorem richOwnersDemand (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) {c} (om : Split.Omissions K f c)
    (seven : 7 ≤ (core K.A K.B c).card)
    (rich : ∀ p ∈ extraOwners K f c, 2 ≤ (sector K (!c) (f p)).card) :
    2 * (core K.A K.B c).card ≤ ∑ w ∈ core K.A K.B (!c), (coreClients K f c w).card := by
  classical
  let D := core K.A K.B c
  let U := extraOwners K f c
  let r (p : V) := 1 + (if p ∈ U then 1 else 0)
  have tn := (taggedCount ho c).trans five
  have req (p) (pd : p ∈ D) : r p ≤ (backupsOf K f c p).card := by
    by_cases pu : p ∈ U
    · simp only [r,if_pos pu] 
      by_contra! few
      have thin := smallBackupThin K ho pref om (by omega) seven pd (by omega)
      have big := rich p pu
      omega
    · simp only [r,if_neg pu,Nat.add_zero]
      exact Split.sevenBackup K ho om pd seven
  have le := variableDemand K ho pref c r req
  have tally : U.card + (tagged f c).card = D.card := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref c)
  have inc : U ⊆ D := Finset.sdiff_subset
  have eq := Finset.card_eq_sum_ite inc
  have mass : (∑ p ∈ D, r p) = D.card + U.card := by
    simp only [r,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_one,← eq]
  change (paired f).card + (∑ p ∈ D, r p) ≤ _ at le
  change 2 * D.card ≤ _
  omega

theorem freeOwnedDisjoint (K : Candidate) (f : V → OperandId 20) (c : Bool) :
    Disjoint (freeFor K f c) (unpairedCoreSigns K f c) := by
  apply Finset.disjoint_left.mpr
  intro i fi ui
  obtain ⟨w,_,eq⟩ := Finset.mem_image.mp ui
  exact memUnused.mp (Finset.mem_sdiff.mp fi).1 w eq

theorem uniqueTotalBudget (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (om : Split.Omissions K f (!c)) (small : (core K.A K.B (!c)).card ≤ 9)
    (unique : (∑ s ∈ pencilDestinations K f c, (Split.clients K f c s).card) ≤ (core K.A K.B c).card) :
    (∑ p ∈ core K.A K.B c, (coreClients K f (!c) p).card) + 3*(core K.A K.B c).card ≤ 12*(pencilDestinations K f c).card := by
  let P := pencilDestinations K f c
  let L := Split.clients K f c
  let I := Split.incidences K f c
  obtain ⟨n,m⟩ := liftedDemand K ho pref c (R := P) Finset.Subset.rfl
  have per (s) (hs : s ∈ P) := Split.uniqueLabelBudget K ho pref om
    (fun _ hp => Split.uniqueOfNoSurplus K ho pref unique hp) small hs
  have b := Finset.sum_le_sum per
  change (∑ s ∈ P, ((I s).card + 3*(L s).card)) ≤ ∑ _s ∈ P, 12 at b
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,smul_eq_mul] at b
  change _ ≤ ∑ s ∈ P, (I s).card at m
  change _ ≤ ∑ s ∈ P, (L s).card at n
  change _ ≤ 12*P.card
  omega

end Cached8101.Restricted
#print axioms Cached8101.Restricted.richOwnersDemand
