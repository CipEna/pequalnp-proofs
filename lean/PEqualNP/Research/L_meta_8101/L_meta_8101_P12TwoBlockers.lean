import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Exposed
namespace Cached8101.Cross
attribute [local irreducible] near vertices
set_option maxHeartbeats 650000

/-- Every vertex has a signed operand missing an entire independent set
of blockers. The blockers may be on either shore. -/
theorem avoidsIndependent (K : Candidate) {p : V} {I : Finset V}
    (apart : ∀x∈I,∀y∈I,¬plane.Adj x y) (out : p∉I) :
    ∃s∈positions K.A K.B p,Disjoint (vertices K.A K.B s) I := by
  let C := Finset.univ \ I
  have cover : Covers C := by
    intro x y edge
    by_cases xi : x∈I
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun yi => apart x xi y yi edge⟩)
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,xi⟩)
  obtain ⟨s,sp,sub⟩:=localContained K cover (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p,out⟩)
  exact ⟨s,sp,Finset.disjoint_left.mpr (fun _ vs => (Finset.mem_sdiff.mp (sub vs)).2)⟩

/-- Blockers off the vertex, independent of the blockers already fixed. -/
noncomputable def usableBlockers (K : Candidate) (p : V) (I : Finset V) (s : OperandId 20) := by
  classical
  exact (vertices K.A K.B s).filter (fun x=>x≠p ∧ ∀u∈I,¬plane.Adj x u)

theorem lastTwoAdjacent (K : Candidate) {p : V} {I : Finset V} {s t : OperandId 20}
    (apart : ∀x∈I,∀y∈I,¬plane.Adj x y) (out : p∉I)
    (blocked : ∀j∈positions K.A K.B p,j≠s → j≠t → ∃x∈I,x∈vertices K.A K.B j)
    {x y} (xs : x∈usableBlockers K p I s) (yt : y∈usableBlockers K p I t) :
    plane.Adj x y := by
  classical
  obtain ⟨xh,xp,xa⟩:=Finset.mem_filter.mp xs
  obtain ⟨yh,yp,ya⟩:=Finset.mem_filter.mp yt
  by_contra h
  let J:=insert x (insert y I)
  have dis : ∀a∈J,∀b∈J,¬plane.Adj a b := by
    intro a ha b hb
    simp only [J,Finset.mem_insert] at ha hb
    rcases ha with rfl|rfl|ha <;> rcases hb with rfl|rfl|hb
    · exact plane.loopless.irrefl _
    · exact h
    · exact xa _ hb
    · exact fun e=>h e.symm
    · exact plane.loopless.irrefl _
    · exact ya _ hb
    · exact fun e=>xa _ ha e.symm
    · exact fun e=>ya _ ha e.symm
    · exact apart _ ha _ hb
  have po : p∉J := by simpa only [J,Finset.mem_insert,not_or] using
    (show p≠x ∧ p≠y ∧ p∉I from ⟨Ne.symm xp,Ne.symm yp,out⟩)
  obtain ⟨j,jp,jd⟩:=avoidsIndependent K dis po
  by_cases js:j=s
  · exact Finset.disjoint_left.mp jd (js ▸ xh) (Finset.mem_insert_self ..)
  by_cases jt:j=t
  · exact Finset.disjoint_left.mp jd (jt ▸ yh) (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  obtain ⟨u,ui,us⟩:=blocked j jp js jt
  exact Finset.disjoint_left.mp jd us (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ui))

/-- The two last signs cannot both have two usable coholders. Their
coholders would give two distinct common neighbors of two vertices. -/
theorem lastTwoSingleton (K : Candidate) {p : V} {I : Finset V} {s t : OperandId 20}
    (apart : ∀x∈I,∀y∈I,¬plane.Adj x y) (out : p∉I)
    (blocked : ∀j∈positions K.A K.B p,j≠s → j≠t → ∃x∈I,x∈vertices K.A K.B j) :
    (usableBlockers K p I s).card≤1 ∨ (usableBlockers K p I t).card≤1 := by
  by_cases sm : (usableBlockers K p I s).card≤1
  · exact Or.inl sm
  right
  obtain ⟨a,aa,b,bb,ne⟩:=Finset.one_lt_card.mp (Nat.lt_of_not_ge sm)
  have sub : usableBlockers K p I t⊆near a∩near b:=by
    intro v vm
    exact Finset.mem_inter.mpr ⟨near_mem.mpr (lastTwoAdjacent K apart out blocked aa vm),
      near_mem.mpr (lastTwoAdjacent K apart out blocked bb vm)⟩
  exact (Finset.card_le_card sub).trans (commonSmall _ _ ne)
end Cached8101.Cross
#print axioms Cached8101.Cross.lastTwoSingleton
