import PEqualNP.Research.L_meta_8101.L_meta_8101_FourPoolGlobal
namespace Cached8101.Restricted
attribute [local irreducible] near vertices

/-- Opposite vertices with at least two incidences into a sector. -/
def doubleCenters (T : Finset V) : Finset V := Finset.univ.filter fun v => 2 ≤ (T ∩ near v).card
theorem centerMem {T : Finset V} {v : V} : v ∈ doubleCenters T ↔ 2 ≤ (T ∩ near v).card := by
  simp only [doubleCenters,Finset.mem_filter,Finset.mem_univ,true_and]

theorem pencilCenter {T : Finset V} {y} (pencil : T ⊆ near y) : doubleCenters T ⊆ {y} := by
  intro p hp
  apply Finset.mem_singleton.mpr
  by_contra diff
  have sub : T ∩ near p ⊆ near p ∩ near y := fun x hx =>
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2,pencil (Finset.mem_inter.mp hx).1⟩
  have le := (Finset.card_le_card sub).trans (commonSmall p y diff)
  have := centerMem.mp hp
  omega

theorem almostPencilCenters {T : Finset V} {a y} (pencil : T.erase a ⊆ near y) :
    doubleCenters T ⊆ insert y (near a) := by
  intro p hp
  by_cases py : p = y
  · exact Finset.mem_insert.mpr (.inl py)
  apply Finset.mem_insert_of_mem
  by_contra off
  have apos : a ∉ near p := fun h => off (near_mem.mpr (near_mem.mp h).symm)
  have sub : T ∩ near p ⊆ near p ∩ near y := by
    intro v vh
    obtain ⟨vt,vp⟩ := Finset.mem_inter.mp vh
    exact Finset.mem_inter.mpr ⟨vp,pencil (Finset.mem_erase.mpr ⟨fun e => apos (e ▸ vp),vt⟩)⟩
  have le := (Finset.card_le_card sub).trans (commonSmall p y py)
  have := centerMem.mp hp
  omega

theorem pairBudget (T : Finset V) : (doubleCenters T).card ≤ T.card.choose 2 := by
  classical
  let B := doubleCenters T
  have pick (p : B) : ∃ Q ⊆ T ∩ near p.val, Q.card=2 := Finset.exists_subset_card_eq (centerMem.mp p.property)
  let h (p : B) := (pick p).choose
  have hs (p : B) : h p ⊆ T ∩ near p.val ∧ (h p).card=2 := (pick p).choose_spec
  have inj : Function.Injective h := by
    intro p q eq
    apply Subtype.ext
    by_contra diff
    have sub : h p ⊆ near p.val ∩ near q.val := fun v vh => Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp ((hs p).1 vh)).2,(Finset.mem_inter.mp ((hs q).1 (eq ▸ vh))).2⟩
    have le := (Finset.card_le_card sub).trans (commonSmall _ _ diff)
    rw [(hs p).2] at le
    omega
  have sub : Finset.univ.image h ⊆ T.powersetCard 2 := by
    intro Q hQ
    obtain ⟨p,_,e⟩ := Finset.mem_image.mp hQ
    rw [←e]
    exact Finset.mem_powersetCard.mpr ⟨(hs p).1.trans Finset.inter_subset_left,(hs p).2⟩
  have le := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe,Finset.card_powersetCard] at le
  exact le

theorem oneRouteCenters (K : Candidate) (f : V → OperandId 20) {c s}
    (pos : 0 < (Split.clients K f c s).card) : (doubleCenters (sector K c s)).card ≤ 6 := by
  classical
  obtain ⟨p,hp⟩ := Finset.card_pos.mp pos
  obtain ⟨_,y,_,_,loc⟩ := (show Split.routes K f c s p from (Finset.mem_filter.mp hp).2)
  have le := (Finset.card_le_card (almostPencilCenters loc)).trans (Finset.card_insert_le y (near p))
  rw [nearFive] at le
  exact le

theorem twoRouteCenters (K : Candidate) (f : V → OperandId 20) {c s}
    (two : 2 ≤ (Split.clients K f c s).card) : (doubleCenters (sector K c s)).card ≤ 3 := by
  rcases Split.twoClientShape K f c s two with small|⟨y,_,inside⟩
  · have b := pairBudget (sector K c s)
    interval_cases n : (sector K c s).card <;> simp_all <;> omega
  · exact (Finset.card_le_card (pencilCenter inside)).trans (by simp)
end Cached8101.Restricted
#print axioms Cached8101.Restricted.twoRouteCenters
