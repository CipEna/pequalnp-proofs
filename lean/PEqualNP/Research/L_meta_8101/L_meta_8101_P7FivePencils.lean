import PEqualNP.Research.L_meta_8101.L_meta_8101_P7TaggedCross
namespace Cached8101.Cross
attribute [local irreducible] near
/-- Among any five points there is a point lying on every three-point
line. Two distinct three-point lines have disjoint complementary pairs. -/
theorem fivePencils (S : Finset V) (size : S.card=5) :
    ∃p∈S,∀y,degree S y=3 → p∈near y := by
  classical
  have pos : S.Nonempty := Finset.card_pos.mp (by omega)
  by_cases ex : ∃u,degree S u=3
  · obtain ⟨u,du⟩ := ex
    let U := near u ∩ S
    let D := S \ U
    have su : U.card=3 := (intersections _ _).trans du
    have sd : D.card=2 := by dsimp only [D]; rw [Finset.card_sdiff_of_subset (show U⊆S from Finset.inter_subset_right),size,su]
    have other (y) (ny : y≠u) (dy : degree S y=3) : D⊆near y := by
      let Y := near y ∩ S
      have sy : Y.card=3 := (intersections _ _).trans dy
      have sub : Y ∩ U⊆near y ∩ near u := fun _ h =>
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp h).1).1,(Finset.mem_inter.mp (Finset.mem_inter.mp h).2).1⟩
      have one := (Finset.card_le_card sub).trans (commonSmall y u ny)
      have w := Finset.card_sdiff_add_card_inter Y U
      have ysub : Y \ U⊆D := fun _ h => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).2,(Finset.mem_sdiff.mp h).2⟩
      have eq : Y \ U=D := Finset.eq_of_subset_of_card_le ysub (by omega)
      intro p pm
      exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp (show p∈Y \ U from eq ▸ pm)).1).1
    by_cases second : ∃v,v≠u ∧ degree S v=3
    · obtain ⟨v,vu,dv⟩ := second
      let Y := near v ∩ S
      have sy : Y.card=3 := (intersections _ _).trans dv
      have comb := Finset.card_union_add_card_inter U Y
      have un := Finset.card_le_card (show U ∪ Y⊆S from Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
      obtain ⟨p,pm⟩ := Finset.card_pos.mp (show 0<(U ∩ Y).card by omega)
      obtain ⟨pu,pv⟩ := Finset.mem_inter.mp pm
      refine ⟨p,(Finset.mem_inter.mp pu).2,fun y dy => ?_⟩
      by_cases above : y=u
      · exact above ▸ (Finset.mem_inter.mp pu).1
      by_cases equal : y=v
      · exact equal ▸ (Finset.mem_inter.mp pv).1
      have sub : D⊆near y ∩ near v := fun _ h => Finset.mem_inter.mpr ⟨other y above dy h,other v vu dv h⟩
      have clash := (Finset.card_le_card sub).trans (commonSmall y v equal)
      omega
    · obtain ⟨p,pm⟩ := Finset.card_pos.mp (show 0<U.card by omega)
      refine ⟨p,(Finset.mem_inter.mp pm).2,fun y dy => ?_⟩
      have same : y=u := by by_contra diff; exact second ⟨y,diff,dy⟩
      exact same ▸ (Finset.mem_inter.mp pm).1
  · obtain ⟨p,pm⟩ := pos
    exact ⟨p,pm,fun y dy => False.elim (ex ⟨y,dy⟩)⟩
end Cached8101.Cross
#print axioms Cached8101.Cross.fivePencils

