import PEqualNP.Research.L_meta_8101.L_meta_8101_AllTwelveEightExcluded
namespace Cached8101.Restricted
open SixCore (core coreMem)
attribute [local irreducible] core near vertices paired
structure BalancedPool (K : Candidate) (f : V → OperandId 20) (c : Bool) : Prop where
  wide : ∀ s∈activePool K f c, 3≤(sector K c s).card
  thin : ∀ p∈core K.A K.B c, (sector K (!c) (f p)).card≤1
  pureArea : ∃ l : Nat, (core K.A K.B c).card+2*l=3*(activePool K f c).card ∧
    (core K.A K.B c).card ≤ 3*(pureSigns K f c).card+3*l

theorem balancedWitnessLoad (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (tight : 42+3*(core K.A K.B c).card=15*(activePool K f c).card)
    (active : ∀ s∈activePool K f c, 0 < (Split.clients K f c s).card) : BalancedPool K f c := by
  classical
  let R := activePool K f c
  let D := core K.A K.B c
  let n (s) := (Split.clients K f c s).card
  let w (s) := (edgeWitness K c s).card
  let a (s) := (sector K c s).card
  let L := R.filter fun s => n s=1
  let P := pureSigns K f c
  let cost (s) := 2*w s+3*n s
  have inc : pencilDestinations K f c ⊆ R := Finset.filter_subset _ _
  have need : D.card≤∑ s∈R,n s := (liftedDemand K ho pref c inc).1
  have want : 21≤∑ s∈R,w s := witnessBudget K ho pref c
  have cap (s) (sm : s∈R) : cost s≤15 := clientWitnessTrade K ho (active s sm)
  have formula : (∑ s∈R,cost s)=2*(∑ s∈R,w s)+3*(∑ s∈R,n s) := by
    simp only [cost,Finset.sum_add_distrib,←Finset.mul_sum]
  have total := incidenceCap R cost 15 cap
  change 42+3*D.card=15*R.card at tight
  have exactLoad : (∑ s∈R,n s)=D.card := by omega
  have typeOfSign (s) (sm : s∈R) : (n s=1 ∧ w s=6) ∨ (n s=3 ∧ w s=3) := by
    have defect := oneDefect R cost 15 cap sm
    have positive := Finset.card_pos.mpr (show R.Nonempty from ⟨s,sm⟩)
    have atmost := cap s sm
    have eq : cost s=15 := by omega
    have upper : n s≤3 := Split.clientsCapacity K ho c s
    have pos : 0<n s := active s sm
    change 2*w s+3*n s=15 at eq
    omega
  have doubleWidth (s) (sm : s∈R) : 3≤a s := by
    by_contra! few
    have b := pairBudget (sector K c s)
    have ws : w s≤(doubleCenters (sector K c s)).card := Finset.card_le_card Finset.inter_subset_left
    change _ ≤ (a s).choose 2 at b
    have h := typeOfSign s sm
    have le : (a s).choose 2 ≤ 1 := Nat.choose_le_choose 2 (show a s ≤ 2 by omega)
    omega
  have class3 (s) (sm : s∈R) (other : s∉L) : n s=3 ∧ a s≤3 := by
    have ne : n s≠1 := fun h => other (Finset.mem_filter.mpr ⟨sm,h⟩)
    obtain ⟨nn,ww⟩ := (typeOfSign s sm).resolve_left (fun h => ne h.1)
    refine ⟨nn,?_⟩
    have two : 2≤(Split.clients K f c s).card := by change 2≤n s; omega
    rcases Split.twoClientShape K f c s two with few|⟨y,_,pencil⟩
    · exact few
    · have wb : w s≤(doubleCenters (sector K c s)).card := Finset.card_le_card Finset.inter_subset_left
      have one := Finset.card_le_card (pencilCenter pencil)
      rw [Finset.card_singleton] at one
      omega
  have pureIn : P⊆R := fun s sm => Finset.mem_union_left _ (pureSubsetFree sm)
  refine ⟨doubleWidth,?_,?_⟩
  · intro p pm
    have uniq : (Split.lanes K f c p).card≤1 := by
      apply Split.uniqueOfNoSurplus K ho pref _ pm
      exact (Finset.sum_le_sum_of_subset_of_nonneg inc (f := n) (fun _ _ _ => Nat.zero_le _)).trans exactLoad.le
    obtain ⟨s,sm,cl⟩ := routedMember K ho pref pm
    by_contra! wide
    have s2 := narrowSole K ho pref (Split.memLanes.mpr ⟨sm,cl⟩) uniq wide
    have s3 : 3≤(sector K c s).card := doubleWidth s (inc sm)
    omega
  · have rs := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _ : L⊆R)
    have cs := Finset.sum_sdiff (Finset.filter_subset _ _ : L⊆R) (f := n)
    have sum1 : (∑ s∈L,n s)=L.card := by
      calc _ = ∑ _∈L,1 := Finset.sum_congr rfl (fun s sm => (Finset.mem_filter.mp sm).2)
           _ = _ := by simp
    have sum3 : (∑ s∈R \ L,n s)=(R \ L).card*3 := by
      calc _ = ∑ _∈R \ L,3 := Finset.sum_congr rfl (fun s sm => (class3 s (Finset.mem_sdiff.mp sm).1 (Finset.mem_sdiff.mp sm).2).1)
           _ = _ := by simp
    change (R \ L).card+L.card=R.card at rs
    change (∑ s∈R \ L,n s)+(∑ s∈L,n s)=(∑ s∈R,n s) at cs
    refine ⟨L.card,by change D.card+2*L.card=3*R.card; omega,?_⟩
    let X := P ∩ L
    have xs : X⊆P := Finset.inter_subset_left
    have xc : X.card≤L.card := Finset.card_le_card Finset.inter_subset_right
    have sc := Finset.card_sdiff_add_card_eq_card xs
    have sa := Finset.sum_sdiff xs (f := a)
    have x6 := incidenceCap X a 6 (fun s sm => activeSix K f c s (active s (pureIn ((Finset.mem_inter.mp sm).1))))
    have r3 := incidenceCap (P \ X) a 3 (fun s sm => (class3 s (pureIn (Finset.mem_sdiff.mp sm).1)
      (fun sl => (Finset.mem_sdiff.mp sm).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp sm).1,sl⟩))).2)
    have cov : D.card≤∑ s∈P,a s := (Finset.card_le_card (pureCovers K ho c)).trans Finset.card_biUnion_le
    change D.card ≤ 3*P.card+3*L.card
    omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.balancedWitnessLoad
