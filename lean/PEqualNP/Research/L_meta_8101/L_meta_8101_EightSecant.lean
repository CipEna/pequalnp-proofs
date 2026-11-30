import PEqualNP.Research.L_meta_8101.L_meta_8101_PureLayoutRestrictions
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
theorem eightFourSecantOwner (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c a} {D : Finset V} (hD : D ⊆ core K.A K.B c) (om : ∀ p ∈ D, Row K f c D p) (tags : 4 ≤ (D ∩ tagged f c).card) (large : 8 ≤ D.card)
    (sec : (near a ∩ D).card = 4) :
    a ∈ core K.A K.B (!c) \ tagged f (!c) := by
  classical
  by_contra out
  let R := D \ near a
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (near a ∩ D).card by omega)
  have ac : color a = !c := boolOpposite (fun e => colorsDiffer (near_mem.mp (Finset.mem_inter.mp hv).1)
    (e.symm.trans (coreMem.mp (hD (Finset.mem_inter.mp hv).2)).1.symm))
  have cap := Split.oppositeClientWidth K ho (a := a) (F := R) (c := c)
    (fun q hq => mem_sameColor.mpr (coreMem.mp (hD (Finset.mem_sdiff.mp hq).1)).1) ac (by
      intro p hp
      obtain ⟨pd,pa⟩ := Finset.mem_sdiff.mp hp
      apply outsidePencilClients K ho pref hD om tags out pd
      have sub : near a ∩ D ⊆ near a ∩ D.erase p := by
        intro q hq
        obtain ⟨qa,qd⟩ := Finset.mem_inter.mp hq
        exact Finset.mem_inter.mpr ⟨qa,Finset.mem_erase.mpr ⟨fun e => pa (e ▸ qa),qd⟩⟩
      exact sec ▸ Finset.card_le_card sub)
  have cnt := Finset.card_sdiff_add_card_inter D (near a)
  rw [Finset.inter_comm D] at cnt
  change R.card + (near a ∩ D).card = D.card at cnt
  change 8 ≤ D.card at large
  change (near a ∩ D).card = 4 at sec
  omega

theorem eightArbitraryPair (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} {D : Finset V} (hD : D ⊆ core K.A K.B c) (om : ∀ p ∈ D, Row K f c D p) (tags : 4 ≤ (D ∩ tagged f c).card) (large : 8 ≤ D.card)
    {X : Finset V} (cap : X.card ≤ 2) : (D ∩ X.biUnion near).card ≤ 7 := by
  by_contra! eight
  obtain ⟨a,_,b,_,ab,ac,bc,sep⟩ := twoFourLines cap (by omega : 8 ≤ (D ∩ X.biUnion near).card)
    (fun w _ => corePencilsAtMostFour K ho pref c hD om tags w)
  exact noDisjointFourSecants K ho pref hD om tags (Finset.mem_sdiff.mp (eightFourSecantOwner K ho pref hD om tags large ac)).2
    (Finset.mem_sdiff.mp (eightFourSecantOwner K ho pref hD om tags large bc)).2 ab ac bc sep

end Cached8101.Restricted
#print axioms Cached8101.Restricted.eightArbitraryPair
