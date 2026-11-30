import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Alignment
namespace Cached8101.Cross.ProfileRoute
attribute [local irreducible] near vertices
set_option maxHeartbeats 800000
variable {K : Candidate} {f : V→OperandId 20} {c : Bool}

/-- Low holder counts and high opposite route sizes must overlap whenever
their total exceeds the number of paired owners. Each overlap costs one
incidence beyond the single-shore route energy. -/
theorem thresholdCost (R : ProfileRoute K f c) (G : ProfileRoute K f (!c))
    (ho : ∀v,Owns K.A K.B v (f v)) (t : Nat) (positive : 0<t) :
    (∑s∈labelsAll K f c,R.n s*(h K f c s-1))+
      ((tagged f c).filter (fun p => h K f c (R.toPacking.label p)≤t)).card+
      ((tagged f (!c)).filter (fun q => t<G.n (G.toPacking.label q))).card≤
        edges (tagged f c) (tagged f (!c))+(paired f).card := by
  classical
  let T:=tagged f c; let M:=tagged f (!c)
  let A:=T.filter (fun p => h K f c (R.toPacking.label p)≤t)
  let B:=M.filter (fun q => t<G.n (G.toPacking.label q))
  let D:=T.filter (fun p => t<G.n (G.toPacking.label (R.toPacking.mate p)))
  let C:=A∩D
  let base (p : V):=h K f c (R.toPacking.label p)-1
  let both (p : V):=max (base p) (G.n (G.toPacking.label (R.toPacking.mate p))-1)
  have dt : D⊆T:=Finset.filter_subset _ _
  have ct : C⊆T:=Finset.inter_subset_right.trans dt
  have onto : T.image R.toPacking.mate=M:=Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr R.toPacking.mates)
    (by rw [Finset.card_image_of_injOn R.toPacking.unique]; exact ((taggedCount ho (!c)).trans (taggedCount ho c).symm).le)
  have same : D.image R.toPacking.mate=B:=by
    ext q
    constructor
    · rintro qm; obtain ⟨p,pd,rfl⟩:=Finset.mem_image.mp qm
      exact Finset.mem_filter.mpr ⟨R.toPacking.mates p (dt pd),(Finset.mem_filter.mp pd).2⟩
    · intro qb; obtain ⟨qm,gt⟩:=Finset.mem_filter.mp qb
      obtain ⟨p,pt,rfl⟩:=Finset.mem_image.mp (onto ▸ qm : q∈T.image R.toPacking.mate)
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨pt,gt⟩,rfl⟩
  have counts:=congrArg Finset.card same; rw [Finset.card_image_of_injOn (R.toPacking.unique.mono dt)] at counts
  have each (p) (pc : p∈C) : base p+1≤both p:=by
    have lo:=(Finset.mem_filter.mp (Finset.mem_inter.mp pc).1).2
    have hi:=(Finset.mem_filter.mp (Finset.mem_inter.mp pc).2).2
    change h K f c (R.toPacking.label p)≤t at lo
    change t<G.n (G.toPacking.label (R.toPacking.mate p)) at hi
    dsimp [base,both]; omega
  have gain:=Finset.sum_le_sum each
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_one] at gain
  have weak : (∑p∈T \ C,base p)≤∑p∈T \ C,both p:=Finset.sum_le_sum (fun _ _ => le_max_left _ _)
  have e₁:=Finset.sum_sdiff (f:=base) ct; have e₂:=Finset.sum_sdiff (f:=both) ct
  have united : (A∪D).card≤T.card:=Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) dt)
  have overlap:=Finset.card_union_add_card_inter A D
  change (A∪D).card+C.card=A.card+D.card at overlap
  have bud : (∑p∈T,both p)≤edges T M:=R.alignedCharges G
  have energy : (∑s∈labelsAll K f c,R.n s*(h K f c s-1))=∑p∈T,base p:=R.routeEnergy
  have tc : T.card=(paired f).card:=taggedCount ho c
  change _+A.card+B.card≤edges T M+_
  omega
end Cached8101.Cross.ProfileRoute
#print axioms Cached8101.Cross.ProfileRoute.thresholdCost

