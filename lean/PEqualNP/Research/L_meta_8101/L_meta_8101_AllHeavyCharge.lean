import PEqualNP.Research.L_meta_8101.L_meta_8101_HeavyPeerRoutes
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
open Split (clients lanes memLanes heavy)

private theorem mateCount {α : Type} [DecidableEq α] (L H : Finset α) [DecidablePred (fun q => ∃ p ∈ H, p ≠ q)]
    (sub : H ⊆ L) (two : H.Nonempty → L.card = 2) :
    H.card ≤ (L.filter fun q => ∃ p ∈ H, p ≠ q).card := by
  classical
  by_cases nz : H.Nonempty
  · have c := two nz
    obtain ⟨p,ph⟩ := nz
    have lp := sub ph
    have er := Finset.card_erase_add_one lp
    obtain ⟨q,qh⟩ := Finset.card_pos.mp (show 0 < (L.erase p).card by omega)
    obtain ⟨qp,ql⟩ := Finset.mem_erase.mp qh
    let C := L.filter fun q => ∃ p ∈ H, p ≠ q
    have qc : q ∈ C := Finset.mem_filter.mpr ⟨ql,p,ph,qp.symm⟩
    by_cases big : 2 ≤ H.card
    · have eq := Finset.eq_of_subset_of_card_le sub (by omega)
      have pc : p ∈ C := Finset.mem_filter.mpr ⟨lp,q,eq ▸ ql,qp⟩
      have n := Finset.one_lt_card.mpr ⟨q,qc,p,pc,qp⟩
      have le := Finset.card_le_card sub
      change H.card ≤ C.card
      omega
    · have n := Finset.card_pos.mpr ⟨q,qc⟩
      change H.card ≤ C.card
      omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp nz]

theorem unrestrictedHeavyCharge (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (om : Split.Omissions K f (!c)) (pens : ∀ q, (near q ∩ core K.A K.B (!c)).card ≤ 4) :
    (∑ s ∈ pencilDestinations K f c, (heavy K f c s).card) + (core K.A K.B c).card ≤
      ∑ s ∈ pencilDestinations K f c, (clients K f c s).card := by
  classical
  let P := pencilDestinations K f c
  let D := core K.A K.B c
  let L := clients K f c
  let H := heavy K f c
  let rel (s) (q : V) := q ∈ L s ∧ ∃ p ∈ H s, p ≠ q
  let C (s) := D.filter (rel s)
  let used (q) := P.filter (fun s => rel s q)
  have per (s) : (H s).card ≤ (C s).card := by
    have eq : (L s).filter (fun q => ∃ p ∈ H s, p ≠ q) = C s := by
      ext q
      constructor <;> intro h
      · obtain ⟨qc,pr⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp qc).1,qc,pr⟩
      · exact Finset.mem_filter.mpr (Finset.mem_filter.mp h).2
    rw [← eq]
    apply mateCount (L s) (H s) (Finset.filter_subset _ _)
    rintro ⟨p,ph⟩
    exact (Finset.mem_filter.mp ph).2.1
  have flip : (∑ s ∈ P, (C s).card) = ∑ q ∈ D, (used q).card := by
    simp only [C,used,Finset.card_eq_sum_ones,Finset.sum_filter]
    exact Finset.sum_comm
  have spare (q) (qd : q ∈ D) : (used q).card + 1 ≤ (lanes K f c q).card := by
    let J := lanes K f c q
    have sub : used q ⊆ J := by
      intro s hs
      obtain ⟨sp,qs,_⟩ := Finset.mem_filter.mp hs
      exact memLanes.mpr ⟨sp,qs⟩
    by_cases nz : (used q).Nonempty
    · obtain ⟨s,su⟩ := nz
      obtain ⟨_,qs,p,ph,pq⟩ := Finset.mem_filter.mp su
      obtain ⟨t,tj,miss⟩ := peerHasSpare K ho pref om ph qs pq
      have out : t ∉ used q := by
        intro tu
        obtain ⟨_,qt,r,rh,rq⟩ := Finset.mem_filter.mp tu
        have eq := peerOwnerEq K ho om pens ph qs pq rh qt rq
        have rc : r ∈ L t := (Finset.mem_filter.mp rh).1
        exact miss (eq ▸ (Finset.mem_filter.mp rc).2.1)
      have inc : used q ⊆ J.erase t := fun s hs => Finset.mem_erase.mpr ⟨fun eq => out (eq ▸ hs),sub hs⟩
      have le := Finset.card_le_card inc
      have er := Finset.card_erase_add_one (show t ∈ J from tj)
      change _ ≤ J.card
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp nz]
      simpa using Split.lanesPos K ho pref (p := q) qd
  have a := (Finset.sum_le_sum (s := P) (fun s _ => per s)).trans_eq flip
  have b := Finset.sum_le_sum spare
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_one] at b
  have z := Split.lanesCount K f c
  change (∑ q ∈ D, (lanes K f c q).card) = ∑ s ∈ P, (L s).card at z
  change (∑ s ∈ P, (H s).card) + D.card ≤ ∑ s ∈ P, (L s).card
  omega

end Cached8101.Restricted
#print axioms Cached8101.Restricted.unrestrictedHeavyCharge
