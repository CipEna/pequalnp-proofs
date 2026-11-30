import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Packing
namespace Cached8101.Cross
attribute [local irreducible] near
namespace Packing
variable {T M : Finset V} {J : Finset (OperandId 20)} (D : Packing T M J)
include D in
theorem groupEnergy : ∑s∈J,(D.group s).card*((D.group s).card-1) ≤ edges T M := by
  classical
  have map : (T : Set V).MapsTo D.label ↑J := fun x xm => D.labels x xm
  have point (s) (_ : s∈J) : (D.group s).card*((D.group s).card-1) ≤
      ∑p∈D.group s, degree T (D.mate p) := by
    have h := Finset.sum_le_sum (s:=D.group s) (fun p pm =>
      show (D.group s).card-1≤degree T (D.mate p) by have t:=D.groupOut pm; omega)
    simpa only [Finset.sum_const,smul_eq_mul] using h
  have upper := Finset.sum_le_sum point
  unfold group at upper
  rw [Finset.sum_fiberwise_of_maps_to map] at upper
  have sub : T.image D.mate⊆M := Finset.image_subset_iff.mpr D.mates
  have into : (∑p∈T,degree T (D.mate p))≤edges T M := by
    unfold edges
    rw [←Finset.sum_image D.unique]
    exact Finset.sum_le_sum_of_subset sub
  exact upper.trans into

private theorem slopes (n : Nat) : 2*n ≤ n*(n-1)+2 ∧ 4*n≤n*(n-1)+6 := by
  by_cases h : n≤4
  · interval_cases n <;> decide
  · have e : n-1+1=n := by omega
    have t := Nat.mul_le_mul_left n (show 4≤n-1 by omega)
    omega

include D in
theorem energyBounds : 2*T.card≤edges T M+2*J.card ∧ 4*T.card≤edges T M+6*J.card := by
  have a := Finset.sum_le_sum (s:=J) (fun s _ => (slopes (D.group s).card).1)
  have b := Finset.sum_le_sum (s:=J) (fun s _ => (slopes (D.group s).card).2)
  rw [←Finset.mul_sum,D.groupSum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at a b
  have en := D.groupEnergy
  omega

/-- If a label class has three members, the plane contains a six-cycle.
Four members would put two points on two distinct partner lines. -/
theorem groupCapThree (s) : (D.group s).card≤3 := by
  classical
  by_contra! many
  obtain ⟨p,pg,q,qg,pq⟩ := Finset.one_lt_card.mp (show 1<(D.group s).card by omega)
  obtain ⟨pt,lp⟩ := Finset.mem_filter.mp pg
  obtain ⟨qt,lq⟩ := Finset.mem_filter.mp qg
  have diff : D.mate p≠D.mate q := fun h => pq (D.unique pt qt h)
  let F:=(D.group s).erase p
  have sub : F.erase q⊆near (D.mate p) ∩ near (D.mate q) := by
    intro r rm
    obtain ⟨rq,rf⟩ := Finset.mem_erase.mp rm
    obtain ⟨rp,rg⟩ := Finset.mem_erase.mp rf
    obtain ⟨rt,lr⟩ := Finset.mem_filter.mp rg
    exact Finset.mem_inter.mpr ⟨D.cross p pt r rt (lp.trans lr.symm) rp,D.cross q qt r rt (lq.trans lr.symm) rq⟩
  have h := (Finset.card_le_card sub).trans (commonSmall _ _ diff)
  have fp : F.card+1=(D.group s).card := Finset.card_erase_add_one pg
  have fq := Finset.card_erase_add_one (show q∈F from Finset.mem_erase.mpr ⟨pq.symm,qg⟩)
  omega
end Packing
theorem edgesMono {A B C D : Finset V} (ac : A⊆C) (bd : B⊆D) : edges A B≤edges C D :=
  (Finset.sum_le_sum (s:=B) (fun y _ => Packing.degreeMono ac y)).trans (Finset.sum_le_sum_of_subset bd)
end Cached8101.Cross
#print axioms Cached8101.Cross.Packing.groupEnergy
#print axioms Cached8101.Cross.Packing.energyBounds
#print axioms Cached8101.Cross.Packing.groupCapThree
