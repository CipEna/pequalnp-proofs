import PEqualNP.Research.L_meta_8101.L_meta_8101_MatchedSizeWindow
namespace Cached8101.Restricted
open SixCore (core coreMem)
attribute [local irreducible] core vertices near
structure ElevenLoads (K : Candidate) (f : V → OperandId 20) (c : Bool) where
  frame : SmallFrame K f c
  idle : OperandId 20
  member : idle∈activePool K f c
  empty : (Split.clients K f c idle).card=0
  five : (activePool K f c).card=5
  others : ∀ s∈activePool K f c, s≠idle → 2≤(Split.clients K f c s).card
  wide : ∀ s∈activePool K f c, 2≤(sector K c s).card

theorem elevenEightLoads (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (a : (core K.A K.B c).card=11) (b : (core K.A K.B (!c)).card=8) :
    Nonempty (ElevenLoads K f c) := by
  classical
  let R := activePool K f c
  let n (s) := (Split.clients K f c s).card
  let w (s) := (edgeWitness K c s).card
  have cap (s) (_ : s∈R) : n s≤3 := Split.clientsCapacity K ho c s
  have unique := (witnessSizeBounds K ho pref c).2.2.1 b (by omega)
  obtain ⟨j,single⟩ := Finset.card_eq_one.mp unique
  have jm : j∈pureSigns K f (!c) := single ▸ Finset.mem_singleton_self j
  have broad : core K.A K.B (!c) ⊆ sector K (!c) j := by simpa only [single,Finset.singleton_biUnion] using pureCovers K ho (!c)
  have fr : SmallFrame K f c := ⟨j,single,broad.trans Finset.inter_subset_left,pureSubsetFree jm⟩
  have sizes := poolSizeBound K ho pref c
  have rc : R.card≤5 := by change R.card+_+2≤_ at sizes; omega
  have need : (core K.A K.B c).card≤∑s∈R,n s :=
    (liftedDemand K ho pref c (Finset.filter_subset _ _ : pencilDestinations K f c⊆R)).1
  have existsIdle : ∃ s∈R,n s=0 := by
    by_contra! all
    exact balancedPairImpossible K ho pref (allAtLeastSix K ho pref) (.inl ⟨a,b⟩)
      (fun s sm => Nat.pos_of_ne_zero (all s sm))
  obtain ⟨z,zm,zn⟩ := existsIdle
  have tot := oneDefect R n 3 cap zm
  have two (s) (sm : s∈R) (ne : s≠z) : 2≤n s := by
    have := twoDefects R n 3 cap zm sm ne; omega
  refine ⟨⟨fr,z,zm,zn,by change R.card=5; omega,two,?_⟩⟩
  intro s sm
  by_cases eq : s=z
  · subst s
    have small (s) (sr : s∈R.erase z) : w s≤3 :=
      (Finset.card_le_card Finset.inter_subset_left).trans (twoRouteCenters K f (two s (Finset.mem_erase.mp sr).2 (Finset.mem_erase.mp sr).1))
    have sum := incidenceCap (R.erase z) w 3 small
    have e := Finset.sum_erase_add R w zm
    have card := Finset.card_erase_add_one zm
    have demand : 21≤∑s∈R,w s := witnessBudget K ho pref c
    have wz : (edgeWitness K c z).Nonempty := Finset.card_pos.mp (show 0<w z by omega)
    obtain ⟨y,yw⟩ := wz
    exact (centerMem.mp (Finset.mem_inter.mp yw).1).trans (Finset.card_le_card Finset.inter_subset_left)
  · have sub : Split.clients K f c s ⊆ sector K c s := fun _ h => (Finset.mem_filter.mp h).2.1
    exact (two s sm eq).trans (Finset.card_le_card sub)
end Cached8101.Restricted
#print axioms Cached8101.Restricted.elevenEightLoads
