import PEqualNP.Research.L_meta_8101.L_meta_8101_OwnerDeficiency
namespace Cached8101.Matching
open SixCore (core coreMem)

structure TightSet (K : Candidate) (k : Nat) (S : Finset V) : Prop where
  size : (S.biUnion (eligible K)).card + k = S.card
  shrink : ∀ T ⊂ S, gap K T < k
  closed : ∀ p ∈ S, ∀ i ∈ eligible K p, ∃ q ∈ S, q ≠ p ∧ i ∈ eligible K q ∧
    color q = !(color p) ∧ vertices K.A K.B i = {p,q}
  inCore : ∀ p ∈ S, p ∈ core K.A K.B (color p)

attribute [local irreducible] eligible gap vertices core paired
set_option maxHeartbeats 1200000 in
theorem attainedDeficiency (K : Candidate) :
    ∃ (f : V → OperandId 20) (S : Finset V), (∀ v, Owns K.A K.B v (f v)) ∧ PrefersSingles K.A K.B f ∧
      TightSet K (paired f).card S ∧ (∀ g : V → OperandId 20, (∀ v, Owns K.A K.B v (g v)) →
        PrefersSingles K.A K.B g → (paired f).card ≤ (paired g).card) := by
  classical
  obtain ⟨S₀,_,high⟩ := (Finset.univ : Finset (Finset V)).exists_max_image (gap K) Finset.univ_nonempty
  let k := gap K S₀
  have all (X) : gap K X ≤ k := high X (Finset.mem_univ _)
  obtain ⟨f,ho,pref,upper⟩ := chooseOptimal K all
  have eq : (paired f).card = k := Nat.le_antisymm upper (gapLower K ho pref S₀)
  have pos := allAtLeastFive K ho pref
  let C := (Finset.univ : Finset (Finset V)).filter (fun X => gap K X = k)
  obtain ⟨S,sC,best⟩ := C.exists_min_image Finset.card ⟨S₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have exactGap := (Finset.mem_filter.mp sC).2
  rw [gap] at exactGap
  have size : (S.biUnion (eligible K)).card + k = S.card := by omega
  have shrink (T) (lt : T ⊂ S) : gap K T < k := by
    have upperT := all T
    have small := Finset.card_lt_card lt
    by_contra! wrong
    have eqT : gap K T = k := by omega
    have lower := best T (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eqT⟩)
    omega
  have keep (p) (ps : p ∈ S) : (S.erase p).biUnion (eligible K) = S.biUnion (eligible K) := by
    have sub : (S.erase p).biUnion (eligible K) ⊆ S.biUnion (eligible K) := by
      intro i hi
      obtain ⟨v,vh,vi⟩ := Finset.mem_biUnion.mp hi
      exact Finset.mem_biUnion.mpr ⟨v,(Finset.mem_erase.mp vh).2,vi⟩
    by_contra diff
    have lt := Finset.card_lt_card ((Finset.ssubset_iff_subset_ne).mpr ⟨sub,diff⟩)
    have er := Finset.card_erase_add_one ps
    have gl := all (S.erase p)
    have same : gap K (S.erase p) = k := by unfold gap at gl ⊢; omega
    have lower := best (S.erase p) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,same⟩)
    omega
  have other (p) (ps : p ∈ S) (i) (pi : i ∈ eligible K p) : ∃ q ∈ S, q ≠ p ∧ i ∈ eligible K q ∧
      color q = !(color p) ∧ vertices K.A K.B i = {p,q} := by
    have ih : i ∈ (S.erase p).biUnion (eligible K) := keep p ps ▸ Finset.mem_biUnion.mpr ⟨p,ps,pi⟩
    obtain ⟨q,qr,qi⟩ := Finset.mem_biUnion.mp ih
    obtain ⟨qp,qs⟩ := Finset.mem_erase.mp qr
    have op := (memEligible.mp pi).1
    have oq := (memEligible.mp qi).1
    have diff : color p ≠ color q := fun e => qp (op.2 q oq.1 e.symm)
    exact ⟨q,qs,qp,qi,boolOpposite diff,pairShape op oq diff⟩
  refine ⟨f,S,ho,pref,⟨by simpa only [eq] using size,by simpa only [eq] using shrink,other,?_⟩,fun g go gp => eq ▸ gapLower K go gp S₀⟩
  intro p ps
  apply coreMem.mpr
  refine ⟨rfl,?_⟩
  intro single
  obtain ⟨q,_,qp,qi,_,_⟩ := other p ps (f p) (memEligible.mpr ⟨ho p,pref p⟩)
  have hit := (memEligible.mp qi).1.1
  rw [pref p single,Finset.mem_singleton] at hit
  exact qp hit

theorem twoEnds (K : Candidate) {k S} (tight : TightSet K k S) {i} (ii : i ∈ S.biUnion (eligible K)) :
    ∃ p q, p ∈ S ∧ q ∈ S ∧ color p ≠ color q ∧ p ≠ q ∧
      S.filter (fun v => i ∈ eligible K v) = {p,q} := by
  classical
  obtain ⟨p,ps,pi⟩ := Finset.mem_biUnion.mp ii
  obtain ⟨q,qs,qp,qi,qc,shape⟩ := tight.closed p ps i pi
  have diff : color p ≠ color q := by rw [qc]; exact Ne.symm (negFlip _)
  refine ⟨p,q,ps,qs,diff,Ne.symm qp,Finset.Subset.antisymm ?_ ?_⟩
  · intro x hx
    have hit := (memEligible.mp (Finset.mem_filter.mp hx).2).1.1
    exact shape ▸ hit
  · intro x hx
    rcases Finset.mem_insert.mp hx with eq|e
    · exact eq ▸ Finset.mem_filter.mpr ⟨ps,pi⟩
    · exact Finset.mem_singleton.mp e ▸ Finset.mem_filter.mpr ⟨qs,qi⟩

noncomputable def leaves (K : Candidate) (S : Finset V) : Finset V := S.filter fun p => (eligible K p).card = 1

theorem leafBudget (K : Candidate) {k S} (tight : TightSet K k S) :
    2*k ≤ (leaves K S).card := by
  classical
  let N := S.biUnion (eligible K)
  let L := leaves K S
  let n (p) := (eligible K p).card
  have mass : (∑ p ∈ S, n p) = 2*N.card := calc
    _ = ∑ p ∈ S, (N.filter fun i => i ∈ eligible K p).card := by
      apply Finset.sum_congr rfl
      intro p ps
      have eq : N.filter (fun i => i ∈ eligible K p) = eligible K p :=
        Finset.Subset.antisymm (fun _ hi => (Finset.mem_filter.mp hi).2) (fun _ hi =>
          Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨p,ps,hi⟩,hi⟩)
      rw [eq]
    _ = ∑ i ∈ N, (S.filter fun p => i ∈ eligible K p).card := by
      simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
      exact Finset.sum_comm
    _ = ∑ _i ∈ N, 2 := by
      apply Finset.sum_congr rfl
      intro i ii
      obtain ⟨p,q,_,_,_,pq,shape⟩ := twoEnds K tight ii
      rw [shape,Finset.card_pair pq]
    _ = _ := by simp [Nat.mul_comm]
  obtain ⟨f,ho,pref⟩ := preferredOwners K.disjoint K.width K.covers
  have pos (p) : 0 < n p := Finset.card_pos.mpr ⟨f p,memEligible.mpr ⟨ho p,pref p⟩⟩
  have ls : L ⊆ S := Finset.filter_subset _ _
  have lo := Finset.sum_le_sum (s := S \ L) (f := fun _ => 2) (g := n) (fun p hp => by
    obtain ⟨ps,no⟩ := Finset.mem_sdiff.mp hp
    have ne : n p ≠ 1 := fun eq => no (Finset.mem_filter.mpr ⟨ps,eq⟩)
    have := pos p
    omega)
  have one := Finset.sum_le_sum (s := L) (f := fun _ => 1) (g := n) (fun p _ => pos p)
  simp only [Finset.sum_const,smul_eq_mul,Nat.mul_one] at one lo
  have rem := Finset.card_sdiff_add_card_eq_card ls
  have total := Finset.sum_sdiff ls (f := n)
  have sz : N.card+k = S.card := tight.size
  change 2*k ≤ L.card; omega

end Cached8101.Matching
#print axioms Cached8101.Matching.attainedDeficiency
#print axioms Cached8101.Matching.leafBudget

