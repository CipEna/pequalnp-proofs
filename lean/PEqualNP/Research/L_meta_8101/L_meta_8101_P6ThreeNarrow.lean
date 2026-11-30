import PEqualNP.Research.L_meta_8101.L_meta_8101_P6NinePool
namespace Cached8101.Restricted
open SixCore (core)
attribute [local irreducible] core vertices near
/-- A thin lane and two other lanes of width at most two leave too few
distinct clients or too few witnesses for nine core vertices. -/
theorem threeNarrowImpossible (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (big : 9≤(core K.A K.B c).card) (few : (activePool K f c).card≤5)
    {s t u} (sm : s∈activePool K f c) (tm : t∈activePool K f c) (um : u∈activePool K f c)
    (ts : t≠s) (us : u≠s) (ut : u≠t) (sw : (sector K c s).card≤1)
    (tw : (sector K c t).card≤2) (uw : (sector K c u).card≤2) : False := by
  classical
  let R := activePool K f c
  let n (i) := (Split.clients K f c i).card
  let w (i) := (edgeWitness K c i).card
  let cost (i) := 2*w i+3*n i
  have dem : (core K.A K.B c).card≤∑i∈R,n i := (liftedDemand K ho pref c (Finset.filter_subset _ _ : pencilDestinations K f c⊆R)).1
  have edge : 21≤∑i∈R,w i := witnessBudget K ho pref c
  have eq : (∑i∈R,cost i)=2*(∑i∈R,w i)+3*(∑i∈R,n i) := by simp only [cost,Finset.sum_add_distrib,←Finset.mul_sum]
  have bounds (i) : n i≤(sector K c i).card ∧ w i≤(sector K c i).card.choose 2 :=
    ⟨Finset.card_le_card (show Split.clients K f c i⊆sector K c i from fun _ h => (Finset.mem_filter.mp h).2.1),
      (Finset.card_le_card Finset.inter_subset_left).trans (pairBudget _)⟩
  have ns := (bounds s).1.trans sw
  have nt := (bounds t).1.trans tw
  have nu := (bounds u).1.trans uw
  have cs : cost s≤3 := by have h := (bounds s).2.trans (Nat.choose_le_choose 2 sw); change w s≤0 at h; dsimp only [cost]; omega
  have ct : cost t≤8 := by have h := (bounds t).2.trans (Nat.choose_le_choose 2 tw); change w t≤1 at h; dsimp only [cost]; omega
  have cu : cost u≤8 := by have h := (bounds u).2.trans (Nat.choose_le_choose 2 uw); change w u≤1 at h; dsimp only [cost]; omega
  let H := ((R.erase s).erase t).erase u
  have tr : t∈R.erase s := Finset.mem_erase.mpr ⟨ts,tm⟩
  have ur : u∈(R.erase s).erase t := Finset.mem_erase.mpr ⟨ut,Finset.mem_erase.mpr ⟨us,um⟩⟩
  have c1 := Finset.card_erase_add_one (show s∈R from sm)
  have c2 := Finset.card_erase_add_one tr
  have c3 := Finset.card_erase_add_one ur
  change H.card+1=_ at c3
  change R.card≤5 at few
  have re (g : OperandId 20→Nat) : (∑i∈H,g i)+g u+g t+g s=∑i∈R,g i := by
    rw [show H=((R.erase s).erase t).erase u from rfl,Finset.sum_erase_add _ _ ur,Finset.sum_erase_add _ _ tr,Finset.sum_erase_add _ _ sm]
  by_cases all : ∀i∈H,0<n i
  · have cap := incidenceCap H cost 15 (fun i im => clientWitnessTrade K ho (all i im))
    have total := re cost
    omega
  · push_neg at all
    obtain ⟨i,im,iz⟩ := all
    have cap := oneDefect H n 3 (fun t _ => Split.clientsCapacity K ho c t) im
    have total := re n
    omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.threeNarrowImpossible
