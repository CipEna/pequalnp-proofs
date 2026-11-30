import PEqualNP.Research.L_meta_8101.L_meta_8101_DoubleNeighborBudget
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core paired vertices near
structure TwelveRouting (K : Candidate) (f : V → OperandId 20) (c : Bool) where
  idle : OperandId 20
  member : idle ∈ activePool K f c
  empty : (Split.clients K f c idle).card=0
  others : ∀ s ∈ activePool K f c, s ≠ idle → (Split.clients K f c s).card=3
  thin : ∀ p ∈ core K.A K.B c, (sector K (!c) (f p)).card ≤ 1

theorem twelveRouting (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (a : (core K.A K.B c).card=12) (b : (core K.A K.B (!c)).card=8) :
    Nonempty (TwelveRouting K f c) := by
  classical
  let R := activePool K f c
  let n (s) := (Split.clients K f c s).card
  have inc : pencilDestinations K f c ⊆ R := Finset.filter_subset _ _
  have load := (liftedDemand K ho pref c inc).1
  change (core K.A K.B c).card ≤ ∑ s ∈ R, n s at load
  have cap (s) (_ : s∈R) : n s≤3 := Split.clientsCapacity K ho c s
  obtain ⟨q,qm⟩ := Finset.card_pos.mp (show 0<(core K.A K.B (!c)).card by omega)
  obtain ⟨j,jm,_⟩ := corePureSign K ho qm
  have pp := Finset.card_pos.mpr (show (pureSigns K f (!c)).Nonempty from ⟨j,jm⟩)
  have pw := poolSizeBound K ho pref c
  change R.card + _ + 2 ≤ _ at pw
  have rc : R.card≤5 := by omega
  have de : ∃ s∈R, n s=0 := by
    by_contra! all
    have localB (s) (sm : s ∈ R) : 2*(edgeWitness K c s).card + 3*n s ≤ 15 :=
      clientWitnessTrade K ho (Nat.pos_of_ne_zero (all s sm))
    have tot := Finset.sum_le_sum localB
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,smul_eq_mul] at tot
    have big : 21 ≤ ∑ s ∈ R, (edgeWitness K c s).card := witnessBudget K ho pref c
    omega
  obtain ⟨z,zm,z0⟩ := de
  have total := oneDefect R n 3 cap zm
  have others (s) (sm : s∈R) (ne : s≠z) : n s=3 := by
    have two := twoDefects R n 3 cap zm sm ne
    have upper := cap s sm
    omega
  refine ⟨⟨z,zm,z0,others,?_⟩⟩
  intro p pm
  have uniq : (Split.lanes K f c p).card ≤ 1 := by
    apply Split.uniqueOfNoSurplus K ho pref _ pm
    have sub := Finset.sum_le_sum_of_subset_of_nonneg inc (f := n) (fun _ _ _ => Nat.zero_le _)
    change (∑ s ∈ pencilDestinations K f c, n s) ≤ _
    omega
  obtain ⟨s,sm,pp⟩ := routedMember K ho pref pm
  have npos : 0<n s := Finset.card_pos.mpr ⟨p,pp⟩
  have sn := others s (inc sm) (fun e => by subst s; omega)
  have sub : Split.clients K f c s ⊆ sector K c s := fun q h => (Finset.mem_filter.mp h).2.1
  have cs := Finset.card_le_card sub
  by_contra! wide
  have le := narrowSole K ho pref (Split.memLanes.mpr ⟨sm,pp⟩) uniq wide
  change (Split.clients K f c s).card=3 at sn
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.twelveRouting
