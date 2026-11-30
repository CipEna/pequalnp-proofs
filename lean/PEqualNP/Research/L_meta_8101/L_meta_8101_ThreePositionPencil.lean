import PEqualNP.Research.L_meta_8101.L_meta_8101_TwelveEightSaturation
namespace Cached8101.Restricted
open SixCore (core coreMem)
attribute [local irreducible] core vertices near
theorem spareMustBeThin (K : Candidate) {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v))
    {c p j h} (pd : p∈core K.A K.B c) (large : 8 ≤ (core K.A K.B c).card)
    (wide : core K.A K.B c ⊆ vertices K.A K.B j)
    (only : ∀ s ∈ positions K.A K.B p, s=f p ∨ s=j ∨ s=h) :
    p∈vertices K.A K.B h ∧ (sector K (!c) h).card≤1 := by
  classical
  obtain ⟨y,ym,yc⟩ := otherOnOwned ho pd
  let D := core K.A K.B c
  let Q := D.erase p \ near y
  have ec := Finset.card_erase_add_one pd
  have split := Finset.card_sdiff_add_card_inter (D.erase p) (near y)
  have cap : (D.erase p ∩ near y).card ≤ 5 := (Finset.card_le_card Finset.inter_subset_right).trans_eq (nearFive y)
  have qtwo : 2≤Q.card := by change (D.erase p).card+1=D.card at ec; change 8≤D.card at large; dsimp only [Q]; omega
  have accepts (q) (qh : q∈Q) : p∈vertices K.A K.B h ∧ sector K (!c) h ⊆ near q := by
    obtain ⟨qr,qy⟩ := Finset.mem_sdiff.mp qh
    obtain ⟨qp,qd⟩ := Finset.mem_erase.mp qr
    have qc := (coreMem.mp qd).1
    have pc := (coreMem.mp pd).1
    have inCover : p∈nearCover q := mem_nearCover.mpr (.inl ⟨pc.trans qc.symm,qp.symm⟩)
    obtain ⟨s,sp,ok⟩ := mem_realized K.covers (nearCovers q) (nearMinimal q) inCover
    have oj : s≠j := by
      intro eq; have bad := mem_nearCover.mp (ok (eq ▸ wide qd)); simp at bad
    have oo : s≠f p := by
      intro eq
      have yh := mem_nearCover.mp (ok (eq ▸ ym))
      exact qy (near_mem.mpr ((yh.resolve_left (fun t => yc (t.1.trans qc))).symm))
    have eq := ((only s sp).resolve_left oo).resolve_left oj
    subst s
    refine ⟨mem_positions.mp sp,fun w wm => ?_⟩
    obtain ⟨hit,col⟩ := Finset.mem_inter.mp wm
    apply near_mem.mpr
    exact (mem_nearCover.mp (ok hit)).resolve_left (fun t => negFlip c ((mem_sameColor.mp col).symm.trans (t.1.trans qc)))
  obtain ⟨q,qm,r,rm,qr⟩ := Finset.one_lt_card.mp qtwo
  have qs := accepts q qm
  have rs := accepts r rm
  have sub : sector K (!c) h ⊆ near q ∩ near r := fun z zm => Finset.mem_inter.mpr ⟨qs.2 zm,rs.2 zm⟩
  exact ⟨qs.1,(Finset.card_le_card sub).trans (commonSmall _ _ qr)⟩
end Cached8101.Restricted
#print axioms Cached8101.Restricted.spareMustBeThin
