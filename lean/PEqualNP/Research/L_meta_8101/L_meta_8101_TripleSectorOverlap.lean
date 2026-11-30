import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101Resume
namespace Cached8101.Restricted

attribute [local irreducible] near

/-- On three sectors, each small or contained in a pencil, at most six points
can have two distinct incidences. -/
theorem tripleSectorOverlap {ι : Type} [DecidableEq ι] (W : Finset ι) (T : Finset V)
    (S : ι → Finset V) (three : W.card = 3)
    (shape : ∀ w ∈ W, (S w).card ≤ 3 ∨ ∃ a, S w ⊆ near a)
    (need : ∀ p ∈ T, 2 ≤ (W.filter fun w => p ∈ S w).card) : T.card ≤ 6 := by
  classical
  have five (w) (hw : w ∈ W) : (S w).card ≤ 5 := by
    rcases shape w hw with lo|⟨a,sub⟩
    · omega
    · exact (Finset.card_le_card sub).trans_eq (nearFive a)
  by_cases small : ∃ w ∈ W, (S w).card ≤ 3
  · obtain ⟨w,ww,low⟩ := small
    let n (a) := (T.filter fun p => p ∈ S a).card
    have flip : (∑ p ∈ T, (W.filter fun i => p ∈ S i).card) = ∑ i ∈ W, n i := by
      simp only [n,Finset.card_eq_sum_ones,Finset.sum_filter]
      exact Finset.sum_comm
    have per (i) : n i ≤ (S i).card := Finset.card_le_card
      (fun v hv => (Finset.mem_filter.mp (show v ∈ T.filter (fun p => p ∈ S i) from hv)).2)
    have cap := incidenceCap (W.erase w) n 5 (fun i hi => (per i).trans (five i (Finset.mem_erase.mp hi).2))
    have sum := Finset.sum_le_sum need
    simp only [Finset.sum_const,smul_eq_mul] at sum
    have eq := Finset.sum_erase_add W n ww
    have er := Finset.card_erase_add_one ww
    have := per w
    omega
  obtain ⟨x,y,z,xy,xz,yz,list⟩ := Finset.card_eq_three.mp three
  have ax (i) (hi : i ∈ W) : ∃ a, S i ⊆ near a := (shape i hi).resolve_left (fun l => small ⟨i,hi,l⟩)
  obtain ⟨a,ha⟩ := ax x (list ▸ by simp)
  obtain ⟨b,hb⟩ := ax y (list ▸ by simp)
  obtain ⟨c,hc⟩ := ax z (list ▸ by simp)
  have covered (p) (pt : p ∈ T) : (p ∈ near a ∧ p ∈ near b) ∨ (p ∈ near a ∧ p ∈ near c) ∨ (p ∈ near b ∧ p ∈ near c) := by
    obtain ⟨i,hi,j,hj,ij⟩ := Finset.one_lt_card.mp (need p pt)
    obtain ⟨iw,pi⟩ := Finset.mem_filter.mp hi
    obtain ⟨jw,pj⟩ := Finset.mem_filter.mp hj
    rw [list] at iw jw
    simp only [Finset.mem_insert,Finset.mem_singleton] at iw jw
    rcases iw with i0|i1|i2 <;> rcases jw with j0|j1|j2
    · exact (ij (i0.trans j0.symm)).elim
    · exact .inl ⟨ha (i0 ▸ pi),hb (j1 ▸ pj)⟩
    · exact .inr (.inl ⟨ha (i0 ▸ pi),hc (j2 ▸ pj)⟩)
    · exact .inl ⟨ha (j0 ▸ pj),hb (i1 ▸ pi)⟩
    · exact (ij (i1.trans j1.symm)).elim
    · exact .inr (.inr ⟨hb (i1 ▸ pi),hc (j2 ▸ pj)⟩)
    · exact .inr (.inl ⟨ha (j0 ▸ pj),hc (i2 ▸ pi)⟩)
    · exact .inr (.inr ⟨hb (j1 ▸ pj),hc (i2 ▸ pi)⟩)
    · exact (ij (i2.trans j2.symm)).elim
  have dup (v : V) (h : T ⊆ near v) : T.card ≤ 6 := by have := (Finset.card_le_card h).trans_eq (nearFive v); omega
  by_cases ab : a = b
  · subst b; exact dup a (fun p hp => by have := covered p hp; tauto)
  by_cases ac : a = c
  · subst c; exact dup a (fun p hp => by have := covered p hp; tauto)
  by_cases bc : b = c
  · subst c; exact dup b (fun p hp => by have := covered p hp; tauto)
  have sub : T ⊆ (near a ∩ near b) ∪ (near a ∩ near c) ∪ (near b ∩ near c) := by
    intro p pt
    simp only [Finset.mem_union, Finset.mem_inter]
    have := covered p pt
    tauto
  have le := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have le' := Finset.card_union_le (near a ∩ near b) (near a ∩ near c)
  have := commonSmall a b ab
  have := commonSmall a c ac
  have := commonSmall b c bc
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.tripleSectorOverlap

