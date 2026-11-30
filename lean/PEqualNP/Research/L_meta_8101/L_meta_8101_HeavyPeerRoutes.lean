import PEqualNP.Research.L_meta_8101.L_meta_8101_EightElevenExcluded
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
open Split (clients targets lanes memLanes heavy)

theorem heavyLine (K : Candidate) {f : V → OperandId 20} {c s p q}
    (hp : p ∈ heavy K f c s) (qc : q ∈ clients K f c s) (pq : p ≠ q) :
    Split.targets K f c s p ⊆ near q := by
  classical
  intro y hy
  have t := (Finset.mem_filter.mp hy).2 (Finset.mem_erase.mpr ⟨pq.symm,(Finset.mem_filter.mp qc).2.1⟩)
  exact near_mem.mpr (near_mem.mp t).symm

theorem peerOwnerEq (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) {c} (om : Split.Omissions K f (!c))
    (pens : ∀ q, (near q ∩ core K.A K.B (!c)).card ≤ 4) {s u p r q}
    (hp : p ∈ heavy K f c s) (qs : q ∈ clients K f c s) (pq : p ≠ q)
    (hr : r ∈ heavy K f c u) (qu : q ∈ clients K f c u) (rq : r ≠ q) : p = r := by
  classical
  let D := near q ∩ core K.A K.B (!c)
  have fill {s p} (hp : p ∈ heavy K f c s) (qc : q ∈ clients K f c s) (pq : p ≠ q) :
      D ⊆ coreClients K f (!c) p ∧ 4 ≤ D.card ∧ p ∈ extraOwners K f (!(!c)) := by
    have sub : Split.targets K f c s p ⊆ D := fun y hy => Finset.mem_inter.mpr
      ⟨heavyLine K hp qc pq hy,(Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1⟩
    have four : 4 ≤ (Split.targets K f c s p).card := (Finset.mem_filter.mp hp).2.2
    have eq : Split.targets K f c s p = D := Finset.eq_of_subset_of_card_le sub ((pens q).trans four)
    have cross : D ⊆ coreClients K f (!c) p := eq ▸ Finset.filter_subset _ _
    have big : 4 ≤ D.card := eq ▸ four
    have pc : p ∈ clients K f c s := (Finset.mem_filter.mp hp).1
    have pd := (Finset.mem_filter.mp pc).1
    refine ⟨cross,big,?_⟩
    rw [Bool.not_not]
    refine Finset.mem_sdiff.mpr ⟨pd,fun tag => ?_⟩
    have b := (Finset.card_le_card cross).trans (Split.tagTargetCap K ho tag)
    omega
  obtain ⟨pp,big,pu⟩ := fill hp qs pq
  obtain ⟨rr,_,ru⟩ := fill hr qu rq
  by_contra diff
  have qc := (coreMem.mp (Finset.mem_filter.mp qs).1).1
  exact Split.commonFourImpossible K ho om pu ru diff (by simpa only [Bool.not_not] using qc) big Finset.inter_subset_left pp rr

theorem peerHasSpare (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (om : Split.Omissions K f (!c)) {s p q}
    (hp : p ∈ heavy K f c s) (qc : q ∈ clients K f c s) (pq : p ≠ q) :
    ∃ t ∈ lanes K f c q, p ∉ sector K c t := by
  classical
  have pd := (Finset.mem_filter.mp (show p ∈ clients K f c s from (Finset.mem_filter.mp hp).1)).1
  have qd := (Finset.mem_filter.mp qc).1
  have line := heavyLine K hp qc pq
  have four := (Finset.mem_filter.mp hp).2.2
  have miss : ¬ coreClients K f (!c) q ⊆ near p := by
    intro h
    have le := Split.mutuallyPencilled K ho pref om pq (by simpa only [Bool.not_not] using pd)
      (by simpa only [Bool.not_not] using qd) h (show Split.targets K f c s p ⊆ coreClients K f (!c) p from Finset.filter_subset _ _) line
    omega
  obtain ⟨y,hy,out⟩ := Finset.not_subset.mp miss
  obtain ⟨yd,hit⟩ := Finset.mem_filter.mp hy
  have yc := (coreMem.mp yd).1
  obtain ⟨t,ts,qt,area⟩ := localizedOwnerDestination K ho pref (p := q) (c := c) (y := y) (coreMem.mp qd).1 yc hit
  refine ⟨t,memLanes.mpr ⟨ts,Finset.mem_filter.mpr ⟨qd,qt,y,yc,hit,area⟩⟩,fun pt => ?_⟩
  exact out (near_mem.mpr (near_mem.mp (area (Finset.mem_erase.mpr ⟨pq,pt⟩))).symm)

end Cached8101.Restricted
#print axioms Cached8101.Restricted.peerHasSpare
