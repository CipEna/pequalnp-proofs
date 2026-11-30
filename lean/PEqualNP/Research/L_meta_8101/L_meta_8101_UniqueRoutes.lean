import PEqualNP.Research.L_meta_8101.L_meta_8101_RoutedBoundary
namespace Cached8101.Split
open SixCore (core coreMem taggedInCore)

/-- Labels through a vertex that actually route at least one target. -/
noncomputable def lanes (K : Candidate) (f : V → OperandId 20) (c : Bool) (p : V) :=
  (pencilDestinations K f c).filter fun s => p ∈ clients K f c s

theorem memLanes {K : Candidate} {f : V → OperandId 20} {c s p} :
    s ∈ lanes K f c p ↔ s ∈ pencilDestinations K f c ∧ p ∈ clients K f c s := Finset.mem_filter

theorem lanesCount (K : Candidate) (f : V → OperandId 20) (c : Bool) :
    ∑ p ∈ core K.A K.B c, (lanes K f c p).card =
    ∑ s ∈ pencilDestinations K f c, (clients K f c s).card := by
  classical
  let D := core K.A K.B c
  let P := pencilDestinations K f c
  let C := clients K f c
  have eq (s) : D.filter (· ∈ C s) = C s := by
    ext p
    exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,h⟩⟩
  change ∑ p ∈ D, (P.filter fun s => p ∈ C s).card = ∑ s ∈ P, (C s).card
  calc
    _ = ∑ s ∈ P, (D.filter fun p => p ∈ C s).card := by
      simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
      exact Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun s _ => congrArg Finset.card (eq s))

theorem lanesPos (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c p} (pd : p ∈ core K.A K.B c) : 1 ≤ (lanes K f c p).card := by
  obtain ⟨y,hit,opp⟩ := otherOnOwned (c := c) (p := p) ho pd
  have yc := boolOpposite (Ne.symm opp)
  obtain ⟨s,hs,ps,sub⟩ := localizedOwnerDestination K ho pref (c := c) (p := p) (y := y) (coreMem.mp pd).1 yc hit
  classical
  have pc : p ∈ clients K f c s := Finset.mem_filter.mpr ⟨pd,ps,y,yc,hit,sub⟩
  exact Finset.card_pos.mpr ⟨s,memLanes.mpr ⟨hs,pc⟩⟩

theorem uniqueOfNoSurplus (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (limit : (∑ s ∈ pencilDestinations K f c, (clients K f c s).card) ≤ (core K.A K.B c).card)
    {p} (pd : p ∈ core K.A K.B c) : (lanes K f c p).card ≤ 1 := by
  classical
  let D := core K.A K.B c
  let n (p : V) := (lanes K f c p).card
  have total := (lanesCount K f c).trans_le limit
  change ∑ p ∈ D, n p ≤ D.card at total
  have lo : (D.erase p).card ≤ ∑ x ∈ D.erase p, n x := by
    simpa using Finset.sum_le_sum (s := D.erase p) (f := fun _ => 1) (g := n)
      (fun x hx => lanesPos K ho pref (Finset.mem_erase.mp hx).2)
  have er := Finset.card_erase_add_one (show p ∈ D from pd)
  have sum := Finset.sum_erase_add D n pd
  change n p ≤ 1
  omega

theorem allOnUniqueLane (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c s p} (sp : s ∈ lanes K f c p) (unique : (lanes K f c p).card ≤ 1) :
    coreClients K f (!c) p ⊆ targets K f c s p := by
  classical
  have pc := (memLanes.mp sp).2
  have pd : p ∈ core K.A K.B c := (Finset.mem_filter.mp pc).1
  intro y hy
  obtain ⟨yd,yt⟩ : y ∈ core K.A K.B (!c) ∧ y ∈ vertices K.A K.B (f p) := Finset.mem_filter.mp hy
  have yc := (coreMem.mp yd).1
  obtain ⟨j,hs,ps,area⟩ := localizedOwnerDestination K ho pref (p := p) (y := y) (c := c) (coreMem.mp pd).1 yc yt
  have pj : p ∈ clients K f c j := Finset.mem_filter.mpr ⟨pd,ps,y,yc,yt,area⟩
  have eq := Finset.card_le_one.mp unique j (memLanes.mpr ⟨hs,pj⟩) s sp
  exact Finset.mem_filter.mpr ⟨hy,eq ▸ area⟩

theorem targetsThreeOfUniquePeer (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c s p q} (om : Omissions K f (!c)) (hs : s ∈ pencilDestinations K f c) (pq : p ≠ q)
    (pc : p ∈ clients K f c s) (qc : q ∈ clients K f c s) (uq : (lanes K f c q).card ≤ 1) :
    (targets K f c s p).card ≤ 3 := by
  classical
  obtain ⟨pd,pr⟩ := Finset.mem_filter.mp pc
  obtain ⟨qd,qr⟩ := Finset.mem_filter.mp qc
  have qAll := allOnUniqueLane K ho pref (p := q) (s := s) (Finset.mem_filter.mpr ⟨hs,qc⟩) uq
  apply mutuallyPencilled K ho pref om pq (by simpa using pd) (by simpa using qd)
  · intro y hy
    have diff := (Finset.mem_filter.mp (qAll hy)).2 (Finset.mem_erase.mpr ⟨pq,pr.1⟩)
    exact near_mem.mpr (near_mem.mp diff).symm
  · exact Finset.filter_subset _ _
  · intro y hy
    have hit := (Finset.mem_filter.mp hy).2 (Finset.mem_erase.mpr ⟨pq.symm,qr.1⟩)
    exact near_mem.mpr (near_mem.mp hit).symm

theorem uniqueLabelBudget (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (om : Omissions K f (!c)) (uniq : ∀ q ∈ core K.A K.B c, (lanes K f c q).card ≤ 1)
    (small : (core K.A K.B (!c)).card ≤ 9) {s} (hs : s ∈ pencilDestinations K f c) :
    (incidences K f c s).card + 3*(clients K f c s).card ≤ 12 := by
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
  change _ + 3*L.card ≤ 12
  by_cases three : 3 ≤ L.card
  · have b := bound 1 (fun p hp => targetsSmall K f c s p (by
      have er := Finset.card_erase_add_one (inc hp); change (S.erase p).card + 1 = S.card at er
      change 2 ≤ (S.erase p).card; omega))
    omega
  by_cases two : 2 ≤ L.card
  · have per (p) (hp : p ∈ L) : (Y p).card ≤ 3 := by
      have er := Finset.card_erase_add_one hp
      obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < (L.erase p).card by omega)
      obtain ⟨qp,qc⟩ := Finset.mem_erase.mp hq
      exact targetsThreeOfUniquePeer K ho pref om hs qp.symm hp qc (uniq q (Finset.mem_filter.mp qc).1)
    have b := bound 3 per
    omega
  have b := bound 9 (fun p _ => (Finset.card_le_card (show Y p ⊆ core K.A K.B (!c) from
    fun y hy => (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1)).trans small)
  omega

theorem fiveAbsoluteTwelve (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (c : Bool) : (core K.A K.B c).card ≤ 12 := by
  classical
  by_contra! high
  have large : 12 ≤ (core K.A K.B c).card := by omega
  obtain ⟨nine,_,sumBound⟩ := twelveNeedsNine K ho pref five c large
  obtain ⟨j,hj⟩ := singletonFreeOfTwelve K ho pref five (!c) (by simpa using large)
  have om := omissions K ho pref hj
  have tags := (taggedCount ho (!c)).trans five
  have lo := demandLower K ho pref (!c) 2 (fun _ hp =>
    (nineHasTwoBackups K ho pref om (by omega) hp (by omega)).ge)
  simp only [Bool.not_not,five,nine] at lo
  let P := pencilDestinations K f c
  let I := incidences K f c
  let L := clients K f c
  have per (s) (hs : s ∈ P) := uniqueLabelBudget K ho pref om
    (fun _ hp => uniqueOfNoSurplus K ho pref (by omega) hp) (by omega) hs
  have mass := (Finset.card_le_card (allTargetsRoute K ho pref c)).trans Finset.card_biUnion_le
  rw [Finset.card_sigma] at mass
  have cap := Finset.sum_le_sum per
  change (∑ s ∈ P, ((I s).card + 3*(L s).card)) ≤ ∑ _s ∈ P, 12 at cap
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at cap
  simp only [Finset.sum_const,smul_eq_mul] at cap
  have n := (Finset.card_le_card (routedCover K ho pref c)).trans Finset.card_biUnion_le
  have width := twelveDestinations K ho pref five c large
  change _ ≤ ∑ s ∈ P, (I s).card at mass
  change _ ≤ ∑ s ∈ P, (L s).card at n
  change P.card + 4 ≤ _ at width
  omega
end Cached8101.Split
#print axioms Cached8101.Split.fiveAbsoluteTwelve
