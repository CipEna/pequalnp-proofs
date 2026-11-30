import PEqualNP.Research.L_meta_8101.L_meta_8101_P10ProfileCounts
namespace Cached8101.Cross.ProfileRoute
attribute [local irreducible] near vertices
set_option maxHeartbeats 700000
variable {K : Candidate} {f : V→OperandId 20} {c : Bool}
variable (R : ProfileRoute K f c) (G : ProfileRoute K f (!c))

/-- The same tagged mate must support its incoming holder demands and its
opposite-direction route. Count the larger of these at each physical vertex. -/
theorem alignedCharges :
    (∑p∈tagged f c,max (h K f c (R.toPacking.label p)-1)
      (G.n (G.toPacking.label (R.toPacking.mate p))-1))≤edges (tagged f c) (tagged f (!c)) := by
  classical
  have costs (p) (pt : p∈tagged f c) :
      max (h K f c (R.toPacking.label p)-1) (G.n (G.toPacking.label (R.toPacking.mate p))-1)≤degree (tagged f c) (R.toPacking.mate p):=by
    have pg : p∈R.toPacking.group (R.toPacking.label p):=Finset.mem_filter.mpr ⟨pt,rfl⟩
    have mt:=R.toPacking.mates p pt
    have mg : R.toPacking.mate p∈G.toPacking.group (G.toPacking.label (R.toPacking.mate p)):=Finset.mem_filter.mpr ⟨mt,rfl⟩
    have inside:=G.toPacking.groupIn mg
    simp only [Bool.not_not] at inside
    exact max_le (R.perTag pg).1 (by change (G.toPacking.group _).card-1≤_; omega)
  have summed:=Finset.sum_le_sum costs
  exact summed.trans (by rw [←Finset.sum_image R.toPacking.unique]; exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr R.toPacking.mates))

theorem routeEnergy :
    (∑s∈labelsAll K f c,R.n s*(h K f c s-1))=∑p∈tagged f c,(h K f c (R.toPacking.label p)-1) := by
  classical
  let T:=tagged f c; let J:=labelsAll K f c
  let before (p : V):=h K f c (R.toPacking.label p)-1
  have map : (T : Set V).MapsTo R.toPacking.label ↑J:=fun p pt => R.toPacking.labels p pt
  have byGroup (s) (sm : s∈J) : R.n s*(h K f c s-1)=∑p∈R.toPacking.group s,before p:=by
    calc
      _ = ∑_p∈R.toPacking.group s,(h K f c s-1) := by rw [Finset.sum_const,smul_eq_mul]
      _ = _ := Finset.sum_congr rfl (fun p pg => by dsimp [before]; rw [(Finset.mem_filter.mp pg).2])
  have fold:=Finset.sum_congr rfl byGroup
  unfold Packing.group at fold; rw [Finset.sum_fiberwise_of_maps_to map] at fold
  exact fold

theorem saturatedCompatibility
    (saturated : (∑s∈labelsAll K f c,R.n s*(h K f c s-1))=edges (tagged f c) (tagged f (!c))) :
    ∀p∈tagged f c,G.n (G.toPacking.label (R.toPacking.mate p))≤h K f c (R.toPacking.label p) := by
  classical
  let T:=tagged f c; let J:=labelsAll K f c
  let before (p : V):=h K f c (R.toPacking.label p)-1
  let after (p : V):=max (before p) (G.n (G.toPacking.label (R.toPacking.mate p))-1)
  have fold : (∑s∈J,R.n s*(h K f c s-1))=∑p∈T,before p:=R.routeEnergy
  change (∑s∈J,R.n s*(h K f c s-1))=_ at saturated
  have budget : (∑p∈T,after p)≤edges (tagged f c) (tagged f (!c)):=R.alignedCharges G
  intro p pt
  have pg : p∈R.toPacking.group (R.toPacking.label p):=Finset.mem_filter.mpr ⟨pt,rfl⟩
  have pos : 0<h K f c (R.toPacking.label p):=Finset.card_pos.mpr ⟨p,R.groupInHeld _ pg⟩
  by_contra! bad
  have lt : before p<after p:=by dsimp [before,after]; omega
  have less : (∑x∈T,before x)<∑x∈T,after x:=Finset.sum_lt_sum (fun x _ => le_max_left _ _) ⟨p,pt,lt⟩
  omega
end Cached8101.Cross.ProfileRoute
#print axioms Cached8101.Cross.ProfileRoute.alignedCharges
#print axioms Cached8101.Cross.ProfileRoute.saturatedCompatibility

