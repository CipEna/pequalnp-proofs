import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101MatchedPencils
namespace Cached8101.Plane21
open SixCore (core coreMem)
theorem matchedPencilThreeSix (K : Candidate) {f : V → OperandId 20}
    (ho : ∀v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (six : 6≤(paired f).card)
    {c j} (unique : pureSigns K f c={j}) {l} (tag : l∈tagged f (!c)) :
    (near l ∩ core K.A K.B c).card≤3 := by
  classical
  let D := core K.A K.B c
  let T := tagged f c
  let N := near l ∩ D
  have four : N.card≤4 := by
    have lim := (Finset.card_le_card (Finset.inter_subset_left : N⊆near l)).trans_eq (nearFive l)
    by_contra! big
    change 4<N.card at big
    have full := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : N⊆near l) (by change (near l).card≤N.card; rw [nearFive]; omega)
    exact Restricted.matchedNoTaggedFull K ho pref tight (by omega) unique tag (full ▸ (Finset.inter_subset_right : N⊆D))
  obtain ⟨a,ac,al,_⟩ := tagPartner ho tag
  simp only [Bool.not_not] at ac
  have card := Finset.card_insert_le a N
  have tc : T.card=(paired f).card := taggedCount ho c
  obtain ⟨p,pt,abs⟩ := Finset.exists_mem_notMem_of_card_lt_card (show (insert a N).card<T.card by omega)
  have pc := mem_sameColor.mp (Finset.mem_filter.mp pt).1
  have ne : f p≠f l := fun eq => abs (Finset.mem_insert.mpr (.inl (sameOwnerInjective ho (pc.trans ac.symm) (eq.trans al.symm))))
  have h := Restricted.matchedAvoidTaggedPencil K ho pref tight (by omega) unique pt tag ne
  have sub : N⊆near l ∩ D.erase p := by
    intro q qm
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp qm).1,Finset.mem_erase.mpr ⟨fun e => abs (Finset.mem_insert_of_mem (e ▸ qm)),(Finset.mem_inter.mp qm).2⟩⟩
  exact (Finset.card_le_card sub).trans h
end Cached8101.Plane21
#print axioms Cached8101.Plane21.matchedPencilThreeSix
