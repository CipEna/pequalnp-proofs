import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Refinement
namespace Cached8101.Cross.ProfileRoute
attribute [local irreducible] near vertices
set_option maxHeartbeats 750000
variable {K : Candidate} {f : V→OperandId 20} {c : Bool}

/-- Every common divisor of the sizes of the first shore's route groups also
divides each fully occupied saturated group on the other shore. -/
theorem blockDivisibility (R : ProfileRoute K f c) (G : ProfileRoute K f (!c))
    (ho : ∀v,Owns K.A K.B v (f v))
    (sat : (∑s∈labelsAll K f (!c),G.n s*(h K f (!c) s-1))=edges (tagged f (!c)) (tagged f c))
    (full : ∀m∈tagged f (!c),G.n (G.toPacking.label m)=h K f (!c) (G.toPacking.label m))
    {r : Nat} (div : ∀s∈labelsAll K f c,r∣R.n s) (j : OperandId 20) : r∣G.n j := by
  classical
  let T:=tagged f c; let M:=tagged f (!c); let J:=labelsAll K f c
  let good (p : V):=G.toPacking.label (R.toPacking.mate p)=j
  let hit (p : V) : Nat:=if good p then 1 else 0
  let D:=T.filter good
  have dt : D⊆T:=Finset.filter_subset _ _
  have onto : T.image R.toPacking.mate=M:=Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr R.toPacking.mates)
    (by rw [Finset.card_image_of_injOn R.toPacking.unique]; exact ((taggedCount ho (!c)).trans (taggedCount ho c).symm).le)
  have eq : D.image R.toPacking.mate=G.toPacking.group j:=by
    ext q
    constructor
    · intro qm; obtain ⟨p,pd,rfl⟩:=Finset.mem_image.mp qm
      exact Finset.mem_filter.mpr ⟨R.toPacking.mates p (dt pd),(Finset.mem_filter.mp pd).2⟩
    · intro qb; obtain ⟨qm,gj⟩:=Finset.mem_filter.mp qb
      obtain ⟨p,pt,rfl⟩:=Finset.mem_image.mp (onto ▸ qm : q∈T.image R.toPacking.mate)
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨pt,gj⟩,rfl⟩
  have counts:=congrArg Finset.card eq; rw [Finset.card_image_of_injOn (R.toPacking.unique.mono dt)] at counts
  have localDiv (s) (sm : s∈J) : r∣∑p∈R.toPacking.group s,hit p:=by
    by_cases yes : ∃x∈R.toPacking.group s,good x
    · obtain ⟨x,xg,gx⟩:=yes
      have one (p) (pg : p∈R.toPacking.group s) : hit p=1:=by
        obtain ⟨xt,xl⟩:=Finset.mem_filter.mp xg
        obtain ⟨pt,pl⟩:=Finset.mem_filter.mp pg
        have agree:=R.refinesFilled G ho sat full pt xt (pl.trans xl.symm)
        have gp : good p:=agree.trans gx
        simp [hit,gp]
      rw [Finset.sum_congr rfl one,Finset.sum_const,smul_eq_mul,Nat.mul_one]
      exact div s sm
    · have zero (p) (pg : p∈R.toPacking.group s) : hit p=0:=by
        have no : ¬good p:=fun gp => yes ⟨p,pg,gp⟩
        simp [hit,no]
      rw [Finset.sum_eq_zero zero]; exact dvd_zero _
  have total:=Finset.dvd_sum localDiv
  have map : (T : Set V).MapsTo R.toPacking.label ↑J:=fun p pt => R.toPacking.labels p pt
  unfold Packing.group at total; rw [Finset.sum_fiberwise_of_maps_to map] at total
  have sum : (∑p∈T,hit p)=D.card:=by simp [D,hit,Finset.sum_boole]
  rw [sum,counts] at total
  exact total
end Cached8101.Cross.ProfileRoute
#print axioms Cached8101.Cross.ProfileRoute.blockDivisibility

