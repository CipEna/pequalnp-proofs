import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Histogram
namespace Cached8101.Cross.ProfileRoute
attribute [local irreducible] near vertices
set_option maxHeartbeats 600000
variable {K : Candidate} {f : V→OperandId 20} {c : Bool}

theorem saturatedDegree (R : ProfileRoute K f c)
    (sat : (∑s∈labelsAll K f c,R.n s*(h K f c s-1))=edges (tagged f c) (tagged f (!c)))
    {p} (pt : p∈tagged f c) :
    degree (tagged f c) (R.toPacking.mate p)=h K f c (R.toPacking.label p)-1 := by
  classical
  let T:=tagged f c; let M:=tagged f (!c)
  let base (q : V):=h K f c (R.toPacking.label q)-1
  let deg (q : V):=degree T (R.toPacking.mate q)
  have le (q) (qt : q∈T) : base q≤deg q:=(R.perTag (s:=R.toPacking.label q) (Finset.mem_filter.mpr ⟨qt,rfl⟩)).1
  have summed : (∑q∈T,deg q)≤edges T M:=by
    dsimp only [deg]; rw [←Finset.sum_image R.toPacking.unique]
    exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr R.toPacking.mates)
  have eq : (∑q∈T,base q)=edges T M:=R.routeEnergy.symm.trans sat
  change deg p=base p
  by_contra bad
  have atp:=le p pt
  have lt : (∑q∈T,base q)<∑q∈T,deg q:=Finset.sum_lt_sum le ⟨p,pt,by omega⟩
  omega

theorem filledNeighborhood (R : ProfileRoute K f c)
    (sat : (∑s∈labelsAll K f c,R.n s*(h K f c s-1))=edges (tagged f c) (tagged f (!c)))
    {p} (pt : p∈tagged f c)
    (full : R.n (R.toPacking.label p)=h K f c (R.toPacking.label p)) :
    (R.toPacking.group (R.toPacking.label p)).erase p=
      (tagged f c).filter (fun q => q∈near (R.toPacking.mate p)) := by
  classical
  have pg : p∈R.toPacking.group (R.toPacking.label p):=Finset.mem_filter.mpr ⟨pt,rfl⟩
  have er:=Finset.card_erase_add_one pg
  apply Finset.eq_of_subset_of_card_le
  · intro q qm
    obtain ⟨ne,qg⟩:=Finset.mem_erase.mp qm
    obtain ⟨qt,ql⟩:=Finset.mem_filter.mp qg
    exact Finset.mem_filter.mpr ⟨qt,R.toPacking.cross p pt q qt ql.symm ne⟩
  · have dg:=R.saturatedDegree sat pt
    change degree (tagged f c) (R.toPacking.mate p)≤_
    change (R.toPacking.group (R.toPacking.label p)).card=_ at full
    omega

/-- If one shore spends all tagged crossings inside its full route groups,
each opposite route group refines that partition under its actual mate map. -/
theorem refinesFilled (R : ProfileRoute K f c) (G : ProfileRoute K f (!c))
    (ho : ∀v,Owns K.A K.B v (f v))
    (sat : (∑s∈labelsAll K f (!c),G.n s*(h K f (!c) s-1))=edges (tagged f (!c)) (tagged f c))
    (full : ∀m∈tagged f (!c),G.n (G.toPacking.label m)=h K f (!c) (G.toPacking.label m))
    {p q} (pt : p∈tagged f c) (qt : q∈tagged f c) (same : R.toPacking.label p=R.toPacking.label q) :
    G.toPacking.label (R.toPacking.mate p)=G.toPacking.label (R.toPacking.mate q) := by
  classical
  by_cases equal : q=p
  · rw [equal]
  let mp:=R.toPacking.mate p; let mq:=R.toPacking.mate q
  have mt : mp∈tagged f (!c):=R.toPacking.mates p pt
  have nt : mq∈tagged f (!c):=R.toPacking.mates q qt
  have ret : G.toPacking.mate mq=q:=by
    have gt:=G.toPacking.mates mq nt
    simp only [Bool.not_not] at gt
    exact sameOwnerInjective ho
      ((mem_sameColor.mp (Finset.mem_filter.mp gt).1).trans (mem_sameColor.mp (Finset.mem_filter.mp qt).1).symm)
      ((G.same mq nt).trans (R.same q qt))
  have sy : (∑s∈labelsAll K f (!c),G.n s*(h K f (!c) s-1))=edges (tagged f (!c)) (tagged f (!(!c))):=by simpa only [Bool.not_not] using sat
  have neighbors:=G.filledNeighborhood sy nt (full mq nt)
  have inc : mp∈near (G.toPacking.mate mq):=by
    rw [ret]; exact near_mem.mpr (near_mem.mp (R.toPacking.cross p pt q qt same equal)).symm
  have mem : mp∈(G.toPacking.group (G.toPacking.label mq)).erase mq:=neighbors ▸ Finset.mem_filter.mpr ⟨mt,inc⟩
  exact (Finset.mem_filter.mp (Finset.mem_erase.mp mem).2).2
end Cached8101.Cross.ProfileRoute
#print axioms Cached8101.Cross.ProfileRoute.saturatedDegree
#print axioms Cached8101.Cross.ProfileRoute.filledNeighborhood
#print axioms Cached8101.Cross.ProfileRoute.refinesFilled

