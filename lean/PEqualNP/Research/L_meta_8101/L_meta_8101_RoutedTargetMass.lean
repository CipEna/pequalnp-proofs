import PEqualNP.Research.L_meta_8101.L_meta_8101_SingletonBackupCounts

namespace Cached8101.Split
open SixCore (core coreMem taggedInCore)

noncomputable def targets (K : Candidate) (f : V → OperandId 20) (c : Bool)
    (s : OperandId 20) (p : V) : Finset V := by
  classical
  exact (coreClients K f (!c) p).filter fun y => (sector K c s).erase p ⊆ near y

noncomputable def incidences (K : Candidate) (f : V → OperandId 20) (c : Bool) (s : OperandId 20) :
    Finset (Σ _ : V, V) := (clients K f c s).sigma (targets K f c s)

private theorem sigmaCover {α β γ : Type} [DecidableEq (Σ _ : α, β)]
    (D : Finset α) (C : α → Finset β) (P : Finset γ) (I : γ → Finset (Σ _ : α, β))
    (h : ∀ p ∈ D, ∀ y ∈ C p, ∃ s ∈ P, Sigma.mk p y ∈ I s) :
    D.sigma C ⊆ P.biUnion I := by
  rintro ⟨p,y⟩ hp
  obtain ⟨pd,cy⟩ := Finset.mem_sigma.mp hp
  exact Finset.mem_biUnion.mpr (h p pd y cy)

theorem allTargetsRoute (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c : Bool) :
    (core K.A K.B c).sigma (coreClients K f (!c)) ⊆ (pencilDestinations K f c).biUnion (incidences K f c) := by
  refine sigmaCover (core K.A K.B c) (coreClients K f (!c)) (pencilDestinations K f c) (incidences K f c) ?_
  classical
  intro p pd y ys
  obtain ⟨yd,yt⟩ : y ∈ core K.A K.B (!c) ∧ y ∈ vertices K.A K.B (f p) := Finset.mem_filter.mp ys
  have yc := (coreMem.mp yd).1
  obtain ⟨s,hs,ps,area⟩ := localizedOwnerDestination K ho pref (p := p) (y := y) (c := c) (coreMem.mp pd).1 yc yt
  have pc : p ∈ clients K f c s := Finset.mem_filter.mpr ⟨pd,ps,y,yc,yt,area⟩
  have yt : y ∈ targets K f c s p := Finset.mem_filter.mpr ⟨ys,area⟩
  exact ⟨s,hs,Finset.mem_sigma.mpr ⟨pc,yt⟩⟩

theorem targetsSmall (K : Candidate) (f : V → OperandId 20) (c s p)
    (two : 2 ≤ ((sector K c s).erase p).card) : (targets K f c s p).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro y hy z hz
  by_contra diff
  have sub : (sector K c s).erase p ⊆ near y ∩ near z := fun w hw =>
    Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hy).2 hw,(Finset.mem_filter.mp hz).2 hw⟩
  have cap := (Finset.card_le_card sub).trans (commonSmall y z diff)
  omega

theorem targetsFour (K : Candidate) (f : V → OperandId 20) (c s p)
    (pencils : ∀ q, (near q ∩ core K.A K.B (!c)).card ≤ 4)
    (one : 1 ≤ ((sector K c s).erase p).card) : (targets K f c s p).card ≤ 4 := by
  classical
  obtain ⟨q,hq⟩ := Finset.card_pos.mp one
  have sub : targets K f c s p ⊆ near q ∩ core K.A K.B (!c) := by
    intro y hy
    obtain ⟨hit,sub⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_inter.mpr ⟨near_mem.mpr (near_mem.mp (sub hq)).symm,(Finset.mem_filter.mp hit).1⟩
  exact (Finset.card_le_card sub).trans (pencils q)

theorem weightedLabel (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (c s)
    (pencils : ∀ q, (near q ∩ core K.A K.B (!c)).card ≤ 4) (small : (core K.A K.B (!c)).card ≤ 13) :
    (incidences K f c s).card + 5*(clients K f c s).card ≤ 18 := by
  classical
  let L := clients K f c s
  let S := sector K c s
  let Y := targets K f c s
  have inc : L ⊆ S := fun p hp => (Finset.mem_filter.mp hp).2.1
  have le := Finset.card_le_card inc
  have cap : L.card ≤ 3 := clientsCapacity K ho c s
  have bound (t : Nat) (per : ∀ p ∈ L, (Y p).card ≤ t) : (incidences K f c s).card ≤ L.card*t := calc
    _ = ∑ p ∈ L, (Y p).card := Finset.card_sigma _ _
    _ ≤ ∑ _p ∈ L, t := Finset.sum_le_sum per
    _ = _ := by simp
  change _ + 5*L.card ≤ 18
  by_cases three : 3 ≤ L.card
  · have b := bound 1 (fun p hp => targetsSmall K f c s p (by
      have er := Finset.card_erase_add_one (inc hp); change (S.erase p).card + 1 = S.card at er; change _ ≤ (S.erase p).card; omega))
    omega
  by_cases two : 2 ≤ L.card
  · have b := bound 4 (fun p hp => targetsFour K f c s p pencils (by
      have er := Finset.card_erase_add_one (inc hp); change (S.erase p).card + 1 = S.card at er; change _ ≤ (S.erase p).card; omega))
    omega
  have b := bound 13 (fun p _ => (Finset.card_le_card (show Y p ⊆ core K.A K.B (!c) from
    fun y hy => (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1)).trans small)
  omega

/-- Each target of a client's own sign needs a route, even if another target
of that same client has already found a route. -/
theorem weightedClientSum (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c : Bool)
    (pencils : ∀ q, (near q ∩ core K.A K.B (!c)).card ≤ 4) (small : (core K.A K.B (!c)).card ≤ 13) :
    (∑ p ∈ core K.A K.B c, (coreClients K f (!c) p).card) + 5*(∑ s ∈ pencilDestinations K f c, (clients K f c s).card) ≤
      18*(pencilDestinations K f c).card := by
  classical
  let P := pencilDestinations K f c
  let I := incidences K f c
  let L := clients K f c
  have m := (Finset.card_le_card (allTargetsRoute K ho pref c)).trans Finset.card_biUnion_le
  rw [Finset.card_sigma] at m
  have n := (Finset.card_le_card (routedCover K ho pref c)).trans Finset.card_biUnion_le
  have cap := Finset.sum_le_sum (s := P) (fun s _ => weightedLabel K ho c s pencils small)
  change (∑ s ∈ P, ((I s).card + 5*(L s).card)) ≤ ∑ _s ∈ P, 18 at cap
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at cap
  simp only [Finset.sum_const,smul_eq_mul] at cap
  change _ ≤ ∑ s ∈ P, (I s).card at m
  change _ ≤ ∑ s ∈ P, (L s).card at n
  change (∑ p ∈ core K.A K.B c, (coreClients K f (!c) p).card) + 5*(∑ s ∈ P, (L s).card) ≤ 18*P.card
  omega
end Cached8101.Split
#print axioms Cached8101.Split.weightedClientSum
