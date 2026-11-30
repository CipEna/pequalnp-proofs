import PEqualNP.Research.L_meta_8101.L_meta_8101_TwelveOmissionBounds
namespace Cached8101.Restricted
open SixCore (core coreMem)
attribute [local irreducible] core near vertices
theorem saturatedFrame (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (a : (core K.A K.B c).card=12) (b : (core K.A K.B (!c)).card=8)
    (seven : 7≤(paired f).card) (eight : (paired f).card≤8) (fr : SmallFrame K f c) (tr : TwelveRouting K f c) :
    (paired f).card=7 ∧ secondary K f c fr.j={tr.idle} ∧
    ∃ y, color y=c ∧ near y⊆core K.A K.B (!c) ∧ Disjoint (near y) (vertices K.A K.B tr.idle) := by
  classical
  let R := secondary K f c fr.j
  let O := omissions K (!c)
  let D := core K.A K.B (!c)
  let Z := R.biUnion O
  have nc := secondaryCount K ho fr
  change R.card+_+3=_ at nc
  obtain ⟨q,qm⟩ := Finset.card_pos.mp (show 0<(core K.A K.B c).card by omega)
  obtain ⟨j,jm,_⟩ := corePureSign K ho qm
  have pp := Finset.card_pos.mpr (show (pureSigns K f c).Nonempty from ⟨j,jm⟩)
  have clean := cleanCount K ho pref tr a
  have width := cleanOutside K ho pref fr
  change (2≤_ → (D \ Z).card≤3) ∧ (4≤_ → (D \ Z).card≤1) at width
  have three := width.1 (by omega)
  have split := Finset.card_sdiff_add_card_inter D Z
  have inter : (D ∩ Z).card ≤ Z.card := Finset.card_le_card Finset.inter_subset_right
  change D.card=8 at b
  have zmin : 5≤Z.card := by omega
  have bounds := secondaryOmissions K ho fr tr a
  have center : tr.idle∈R := by
    by_contra no
    have z : Z.card ≤ R.card := by
      simpa only [Nat.mul_one] using Finset.card_biUnion_le_card_mul R O 1 (fun s sm => bounds.1 s sm (fun eq => no (eq ▸ sm)))
    omega
  obtain ⟨q3,cap⟩ := bounds.2 center
  have sr := Finset.card_erase_add_one center
  have rest : ((R.erase tr.idle).biUnion O).card ≤ (R.erase tr.idle).card := by
    simpa only [Nat.mul_one] using Finset.card_biUnion_le_card_mul (R.erase tr.idle) O 1
      (fun s sm => bounds.1 s (Finset.mem_erase.mp sm).2 (Finset.mem_erase.mp sm).1)
  have byParts : Z = O tr.idle ∪ (R.erase tr.idle).biUnion O := by
    calc Z = (insert tr.idle (R.erase tr.idle)).biUnion O := congrArg (Finset.biUnion · O) (Finset.insert_erase center).symm
         _ = _ := Finset.biUnion_insert
  have zz : Z.card ≤ (O tr.idle).card + ((R.erase tr.idle).biUnion O).card := by
    rw [byParts]; exact Finset.card_union_le _ _
  change (O tr.idle).card ≤ 5 at cap
  have k7 : (paired f).card=7 := by
    by_contra no
    have one := width.2 (by omega)
    omega
  have r1 := Finset.eq_singleton_iff_unique_mem.mpr (show tr.idle∈R ∧ ∀ s ∈ R, s=tr.idle from
    ⟨center,fun s sm => Finset.card_le_one.mp (show R.card≤1 by omega) s sm tr.idle center⟩)
  have uniq := fr.unique
  have notj := (Finset.mem_erase.mp center).1
  have noPure : tr.idle∉pureSigns K f (!c) := fun h => notj (Finset.mem_singleton.mp (uniq ▸ h))
  have free := (Finset.mem_sdiff.mp (Finset.mem_erase.mp center).2).1
  have pos : 0 < (O tr.idle).card := by omega
  obtain ⟨y,ym,sub⟩ := oneOmitPencil K free noPure (Finset.card_pos.mp pos)
  have eq : O tr.idle=near y := Finset.eq_of_subset_of_card_le sub (by rw [nearFive]; omega)
  refine ⟨k7,r1,y,by simpa only [Bool.not_not] using mem_sameColor.mp (Finset.mem_inter.mp ym).2,?_,?_⟩
  · rw [←eq]; exact Finset.filter_subset _ _
  · apply Finset.disjoint_left.mpr
    intro p pm
    exact (Finset.mem_filter.mp (show p∈O tr.idle from eq ▸ pm)).2.2.1
end Cached8101.Restricted
#print axioms Cached8101.Restricted.saturatedFrame
