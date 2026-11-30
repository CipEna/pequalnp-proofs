import PEqualNP.Research.L_meta_8101.L_meta_8101_TenAnchorFacts
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices near omissions
noncomputable def uncoveredRows (K : Candidate) (f : V → OperandId 20) (c : Bool) :=
  (core K.A K.B (!c)) \ (core K.A K.B c \ tagged f c).biUnion near
theorem uncoveredRowsSpec {K : Candidate} {f : V → OperandId 20} {c q} (h : q∈uncoveredRows K f c) :
    q∈core K.A K.B (!c) ∧ q∉(core K.A K.B c \ tagged f c).biUnion near := Finset.mem_sdiff.mp h
attribute [local irreducible] uncoveredRows
private theorem assignFree (K : Candidate) {f : V → OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (seven : 7≤(paired f).card)
    {c} (a : (core K.A K.B c).card=10) (T : TenPool K f c) (q : V) (h : q∈uncoveredRows K f c) :
    ∃s∈secondary K f c T.frame.j,2≤(sector K c s).card ∧ q∈omissions K (!c) s := by
  have qh := @uncoveredRowsSpec K f c q h
  apply (@freeRow K f ho pref seven c T.frame q qh.1 qh.2).elim
  intro s hs
  have wide : 2≤(sector K c s).card := by
    by_contra! narrow
    apply (secondaryThinAnchor K ho pref tight a T hs.1 (by omega)).elim
    intro u hu
    exact qh.2 (Finset.mem_biUnion.mpr ⟨u,hu.1,hu.2.2 hs.2⟩)
  exact ⟨s,hs.1,wide,hs.2⟩
attribute [local irreducible] secondary
theorem absentPencilCount (K : Candidate) {f : V → OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (seven : 7≤(paired f).card)
    {c} (a : (core K.A K.B c).card=10) (T : TenPool K f c) :
    (uncoveredRows K f c).card + (pureSigns K f c).card + 3 ≤ (paired f).card := by
  classical
  let F := secondary K f c T.frame.j
  let W := F.filter fun s => 2≤(sector K c s).card
  have cv : uncoveredRows K f c⊆W.biUnion (omissions K (!c)) := by
    intro q h
    apply (@assignFree K f ho pref S tight seven c a T q h).elim
    intro s hs
    exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_filter.mpr ⟨hs.1,hs.2.1⟩,hs.2.2⟩
  have cap (s) (sm : s∈W) : (omissions K (!c) s).card≤1 := by
    have w : 2≤(sector K c s).card := (Finset.mem_filter.mp sm).2
    exact doubleOmitCap K (by simpa only [Bool.not_not] using w)
  have b := (Finset.card_le_card cv).trans (Finset.card_biUnion_le_card_mul W _ 1 cap)
  have r : W.card≤F.card := Finset.card_filter_le _ _
  have count := secondaryCount K ho T.frame
  change F.card+_+3=_ at count
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.absentPencilCount
