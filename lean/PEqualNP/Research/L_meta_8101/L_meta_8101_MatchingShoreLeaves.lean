import PEqualNP.Research.L_meta_8101.L_meta_8101_MatchingInterior
namespace Cached8101.Matching
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core eligible vertices

def sideSet (S : Finset V) (c : Bool) := S ∩ sameColor c

theorem sideSum (S : Finset V) (c : Bool) : (sideSet S c).card + (sideSet S (!c)).card = S.card := by
  have sub : sideSet S (!c) ⊆ S := Finset.inter_subset_left
  have eq : S \ sideSet S (!c) = sideSet S c := by
    ext p
    constructor
    · intro h
      obtain ⟨ps,no⟩ := Finset.mem_sdiff.mp h
      refine Finset.mem_inter.mpr ⟨ps,mem_sameColor.mpr ?_⟩
      by_contra ne
      exact no (Finset.mem_inter.mpr ⟨ps,mem_sameColor.mpr (boolOpposite (Ne.symm ne))⟩)
    · intro h
      obtain ⟨ps,pc⟩ := Finset.mem_inter.mp h
      exact Finset.mem_sdiff.mpr ⟨ps,fun bad =>
        negFlip c ((mem_sameColor.mp (Finset.mem_inter.mp bad).2).symm.trans (mem_sameColor.mp pc))⟩
  rw [←eq]
  exact Finset.card_sdiff_add_card_eq_card sub

/-- Every Hall edge contributes exactly one endpoint on a fixed shore. -/
theorem shoreDegree (K : Candidate) {k S} (tight : TightSet K k S) (c : Bool) :
    (∑ p ∈ sideSet S c, (eligible K p).card) = (S.biUnion (eligible K)).card := by
  classical
  let N := S.biUnion (eligible K)
  let X := sideSet S c
  have one (i) (hi : i ∈ N) : (X.filter fun v => i ∈ eligible K v).card = 1 := by
    obtain ⟨p,ps,pi⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨q,qs,_,qi,qc,_⟩ := tight.closed p ps i pi
    have existsP : ∃ a ∈ X, i ∈ eligible K a := by
      by_cases pc : color p = c
      · exact ⟨p,Finset.mem_inter.mpr ⟨ps,mem_sameColor.mpr pc⟩,pi⟩
      · have eq := boolOpposite (Ne.symm pc)
        exact ⟨q,Finset.mem_inter.mpr ⟨qs,mem_sameColor.mpr (by simpa only [eq,Bool.not_not] using qc)⟩,qi⟩
    obtain ⟨a,ax,ai⟩ := existsP
    refine Finset.card_eq_one.mpr ⟨a,Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨ax,ai⟩,?_⟩⟩
    intro b bh
    obtain ⟨bx,bi⟩ := Finset.mem_filter.mp bh
    exact (memEligible.mp ai).1.2 b (memEligible.mp bi).1.1
      ((mem_sameColor.mp (Finset.mem_inter.mp bx).2).trans (mem_sameColor.mp (Finset.mem_inter.mp ax).2).symm)
  calc
    _ = ∑ p ∈ X, (N.filter fun i => i ∈ eligible K p).card := by
      apply Finset.sum_congr rfl
      intro p px
      have eq : N.filter (fun i => i ∈ eligible K p) = eligible K p :=
        Finset.Subset.antisymm (fun _ hi => (Finset.mem_filter.mp hi).2) (fun i hi =>
          Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨p,(Finset.mem_inter.mp px).1,hi⟩,hi⟩)
      rw [eq]
    _ = ∑ i ∈ N, (X.filter fun p => i ∈ eligible K p).card := by
      simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
      exact Finset.sum_comm
    _ = _ := by simp only [Finset.sum_congr rfl one,Finset.sum_const,smul_eq_mul,Nat.mul_one,N]

theorem shoreLeafBudget (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : TightSet K (paired f).card S) (c : Bool) :
    (sideSet S c).card + (paired f).card ≤ (sideSet (leaves K S) c).card + (sideSet S (!c)).card := by
  classical
  let X := sideSet S c
  let L := sideSet (leaves K S) c
  let n (p) := (eligible K p).card
  have sub : L ⊆ X := fun _ h => Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp h).1).1,(Finset.mem_inter.mp h).2⟩
  have pos (p) : 0 < n p := Finset.card_pos.mpr ⟨f p,memEligible.mpr ⟨ho p,pref p⟩⟩
  have large := Finset.sum_le_sum (s := X \ L) (f := fun _ => 2) (g := n) (fun p hp => by
    obtain ⟨px,out⟩ := Finset.mem_sdiff.mp hp
    have ne : n p ≠ 1 := fun eq => out (Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp px).1,eq⟩,(Finset.mem_inter.mp px).2⟩)
    have := pos p; omega)
  have low := Finset.sum_le_sum (s := L) (f := fun _ => 1) (g := n) (fun p _ => pos p)
  simp only [Finset.sum_const,smul_eq_mul,Nat.mul_one] at low large
  have rem := Finset.card_sdiff_add_card_eq_card sub
  have total := Finset.sum_sdiff sub (f := n)
  have degree : (∑ p ∈ X, n p) = (S.biUnion (eligible K)).card := shoreDegree K tight c
  have sz := tight.size
  have parts : X.card + (sideSet S (!c)).card = S.card := sideSum S c
  change X.card + _ ≤ L.card + _
  omega

theorem allLeavesAgainstMinimum (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : TightSet K (paired f).card S) {c} (small : (core K.A K.B (!c)).card = (paired f).card) :
    sideSet S c ⊆ leaves K S := by
  have sub : sideSet S (!c) ⊆ core K.A K.B (!c) := fun p hp =>
    (mem_sameColor.mp (Finset.mem_inter.mp hp).2) ▸ tight.inCore p (Finset.mem_inter.mp hp).1
  have upper := (Finset.card_le_card sub).trans small.le
  have budget := shoreLeafBudget K ho pref tight c
  have inc : sideSet (leaves K S) c ⊆ sideSet S c := Finset.inter_subset_inter (Finset.filter_subset _ _) Finset.Subset.rfl
  have eq := Finset.eq_of_subset_of_card_le inc (by omega)
  exact eq ▸ Finset.inter_subset_left
end Cached8101.Matching
#print axioms Cached8101.Matching.shoreLeafBudget
#print axioms Cached8101.Matching.allLeavesAgainstMinimum

