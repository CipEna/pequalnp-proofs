import PEqualNP.Research.L_meta_8101.L_meta_8101_P7CrossMoments
namespace Cached8101.Cross
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem planeMeet : ∀p q : V,p≠q → color p=color q → (near p ∩ near q).Nonempty := by decide
attribute [local irreducible] near
theorem totalPairs {A : Finset V} {c} (ap : A⊆sameColor c) : pairSum A (sameColor (!c))=A.card.choose 2 := by
  classical
  apply Nat.le_antisymm (pairs _ _)
  let F (y : V) := (A.filter fun x => x∈near y).powersetCard 2
  have sub : A.powersetCard 2⊆(sameColor (!c)).biUnion F := by
    intro R rm
    obtain ⟨ra,sz⟩ := Finset.mem_powersetCard.mp rm
    obtain ⟨p,pm,q,qm,ne⟩ := Finset.one_lt_card.mp (show 1<R.card by omega)
    have eq : ({p,q}:Finset V)=R := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨pm,Finset.singleton_subset_iff.mpr qm⟩) (by simp [sz,ne])
    have pc := mem_sameColor.mp (ap (ra pm))
    have qc := mem_sameColor.mp (ap (ra qm))
    obtain ⟨y,ym⟩ := planeMeet p q ne (pc.trans qc.symm)
    obtain ⟨yp,yq⟩ := Finset.mem_inter.mp ym
    have yc := boolOpposite (colorsDiffer (near_mem.mp yp))
    refine Finset.mem_biUnion.mpr ⟨y,mem_sameColor.mpr (pc ▸ yc),Finset.mem_powersetCard.mpr ⟨?_,sz⟩⟩
    intro x xm
    refine Finset.mem_filter.mpr ⟨ra xm,?_⟩
    have h := Finset.mem_insert.mp (eq ▸ xm)
    rcases h with h|h
    · exact h ▸ near_mem.mpr (near_mem.mp yp).symm
    · exact Finset.mem_singleton.mp h ▸ near_mem.mpr (near_mem.mp yq).symm
  have h := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  simpa only [Finset.card_powersetCard,F,pairSum,degree] using h

private theorem perDegree : ∀ i n : Fin 6, i.val*n.val≤n.val.choose 2+(i.val+1).choose 2 := by decide
theorem tangent (A B : Finset V) (i : Fin 6) :
    i.val*edges A B ≤ pairSum A B+B.card*(i.val+1).choose 2 := by
  have h := Finset.sum_le_sum (s:=B) (fun y _ => perDegree i ⟨degree A y,by have := maxDegree A y; omega⟩)
  simpa only [edges,pairSum,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] using h

/-- All integer supporting lines of the degree-pair cost on both parts of
the line shore. This test also bounds the crossing count from above. -/
def feasible (a b e : Nat) : Prop :=
  e≤5*a ∧ ∀i j : Fin 6, i.val*e+j.val*(5*a-e)≤a.choose 2+b*(i.val+1).choose 2+(21-b)*(j.val+1).choose 2

theorem feasibleOf {A B : Finset V} {c} (ap : A⊆sameColor c) (bp : B⊆sameColor (!c)) :
    feasible A.card B.card (edges A B) := by
  let R := sameColor (!c) \ B
  have es : edges A R+edges A B=edges A (sameColor (!c)) := Finset.sum_sdiff bp
  rw [total ap] at es
  have ps : pairSum A R+pairSum A B=pairSum A (sameColor (!c)) := Finset.sum_sdiff bp
  rw [totalPairs ap] at ps
  have rs : R.card+B.card=21 := (Finset.card_sdiff_add_card_eq_card bp).trans ((by decide : ∀d,(sameColor d).card=21) _)
  refine ⟨by omega,fun i j => ?_⟩
  have l := tangent A B i
  have r := tangent A R j
  rw [show 5*A.card-edges A B=edges A R by omega,show 21-B.card=R.card by omega]
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.totalPairs
#print axioms Cached8101.Cross.feasibleOf
