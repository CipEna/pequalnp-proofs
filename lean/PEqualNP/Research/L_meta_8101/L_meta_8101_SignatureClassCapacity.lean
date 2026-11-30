import PEqualNP.Research.L_meta_8101.L_meta_8101_PureSignatureDemand
namespace Cached8101.Restricted
open SixCore (core coreMem)
attribute [local irreducible] core paired vertices near signature
theorem classCapacity (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) {c} {Y : Finset V} {I : Finset (OperandId 20)}
    (hy : Y ⊆ protectedTags f c) (fixed : ∀ p∈Y, signature K f c p=I) (lo : 1≤I.card) (hi : I.card≤3) :
    Y.card+I.card ≤ 6 := by
  classical
  by_contra! large
  obtain ⟨Z,zy,sz⟩ := Finset.exists_subset_card_eq (show 7-I.card ≤ Y.card by omega)
  have tag (p : Z) : p.val∈tagged f c := (Finset.mem_sdiff.mp (hy (zy p.property))).1
  let g (p : Z) := (tagPartner ho (tag p)).choose
  have spec (p : Z) := (tagPartner ho (tag p)).choose_spec
  have eq (p : Z) : f (g p)=f p.val := (spec p).2.1
  have inj : Function.Injective g := by
    intro p q h
    apply Subtype.ext
    exact sameOwnerInjective ho ((mem_sameColor.mp (Finset.mem_filter.mp (tag p)).1).trans
      (mem_sameColor.mp (Finset.mem_filter.mp (tag q)).1).symm) ((eq p).symm.trans ((congrArg f h).trans (eq q)))
  let B (p : Z) := (near (g p) ∩ Z).powersetCard 2
  have c3 (p : Z) : 3 ≤ (B p).card := by
    have zp := zy p.property
    have d := dominantRows K ho pref tight (hy zp) (spec p).1 (eq p) (zy.trans hy)
      (fun q qz => ((fixed _ zp).trans (fixed q (zy qz)).symm).subset)
    rw [fixed _ zp] at d
    change Z.card + I.card ≤ (near (g p) ∩ Z).card + 4 at d
    have low : 3 ≤ (near (g p) ∩ Z).card := by omega
    change 3 ≤ ((near (g p) ∩ Z).powersetCard 2).card
    rw [Finset.card_powersetCard]
    exact (by decide : 3≤ Nat.choose 3 2).trans (Nat.choose_le_choose 2 low)
  have apart : (Set.univ : Set Z).PairwiseDisjoint B := by
    intro p _ q _ ne
    apply Finset.disjoint_left.mpr
    intro U up uq
    obtain ⟨ip,u2⟩ := Finset.mem_powersetCard.mp up
    obtain ⟨iq,_⟩ := Finset.mem_powersetCard.mp uq
    have sub : U ⊆ near (g p) ∩ near (g q) := fun v vm =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (ip vm)).1,(Finset.mem_inter.mp (iq vm)).1⟩
    have := (Finset.card_le_card sub).trans (commonSmall _ _ (inj.ne ne))
    omega
  have sub : Finset.univ.biUnion B ⊆ Z.powersetCard 2 := by
    intro U um; obtain ⟨p,_,up⟩ := Finset.mem_biUnion.mp um
    obtain ⟨inside,n⟩ := Finset.mem_powersetCard.mp up
    exact Finset.mem_powersetCard.mpr ⟨inside.trans Finset.inter_subset_right,n⟩
  have upper := Finset.card_le_card sub
  rw [Finset.card_biUnion (by simpa only [Finset.coe_univ] using apart),Finset.card_powersetCard] at upper
  have lower := Finset.sum_le_sum (s := Finset.univ) (fun (p : Z) _ => c3 p)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul] at lower
  have bad : Z.card*3 ≤ Z.card.choose 2 := lower.trans upper
  have cases : Z.card=4 ∨ Z.card=5 ∨ Z.card=6 := by omega
  rcases cases with h|h|h <;> rw [h] at bad <;> contradiction
end Cached8101.Restricted
#print axioms Cached8101.Restricted.classCapacity
