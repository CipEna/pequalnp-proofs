import PEqualNP.Research.L_meta_8101.L_meta_8101_EN9Rules
namespace Cached8101.EN9
set_option linter.unusedVariables false
variable {m : Model}
theorem otherBackup {p r : Nat} (wide : 2 ≤ (backups m p).card) :
    ∃ i ∈ backups m p, i ≠ r := by
  classical
  by_contra! all
  have sub : backups m p ⊆ {r} := fun i hi => Finset.mem_singleton.mpr (all i hi)
  have b := Finset.card_le_card sub
  simp only [Finset.card_singleton] at b
  omega

theorem widthCut (h : Rules m) {p a b c : Nat} (hp : p < size false)
    (ha : a < extras true) (hb : b < extras true) (hc : c < extras true)
    (cnt : ({a,b,c} : Finset Nat).card = 3) :
    ¬m.mem false p (2+a) ∨ ¬m.mem false p (2+b) ∨ ¬m.mem false p (2+c) := by
  classical
  by_contra! all
  obtain ⟨x,y,z⟩ := all
  have sub : ({a,b,c} : Finset Nat) ⊆ backups m p :=
    Finset.insert_subset ((memBack m p a).mpr ⟨ha,x⟩) (Finset.insert_subset ((memBack m p b).mpr ⟨hb,y⟩)
      (Finset.singleton_subset_iff.mpr ((memBack m p c).mpr ⟨hc,z⟩)))
  have bound := (Finset.card_le_card sub).trans (h.width p hp)
  omega

theorem pencilCut (h : Rules m) {a b c d e y : Nat} (hy : y < size true)
    (inside : ({a,b,c,d,e} : Finset Nat) ⊆ Finset.range (size false)) (card : ({a,b,c,d,e} : Finset Nat).card = 5) :
    ¬m.edge a y ∨ ¬m.edge b y ∨ ¬m.edge c y ∨ ¬m.edge d y ∨ ¬m.edge e y := by
  classical
  by_contra! all
  have bound := h.pencil {a,b,c,d,e} y inside hy (fun x hx => by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> tauto)
  omega
theorem onePick {p : Nat} (wide : 1 ≤ (backups m p).card) : m.mem false p 2 ∨ m.mem false p 3 ∨ m.mem false p 4 ∨ m.mem false p 5 := by
  obtain ⟨i,hit⟩ := Finset.card_pos.mp (by omega : 0 < (backups m p).card)
  obtain ⟨rb,mem⟩ := (memBack m p i).mp hit
  change i < 4 at rb
  have choices : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases choices with rfl|rfl|rfl|rfl
  · exact (.inl mem)
  · exact (.inr (.inl mem))
  · exact (.inr (.inr (.inl mem)))
  · exact (.inr (.inr (.inr mem)))
theorem pickApart0 {p : Nat} (wide : 2 ≤ (backups m p).card) : m.mem false p 3 ∨ m.mem false p 4 ∨ m.mem false p 5 := by
  obtain ⟨i,hit,off⟩ := otherBackup (r := 0) wide
  obtain ⟨rb,mem⟩ := (memBack m p i).mp hit
  change i < 4 at rb
  have choices : i=1 ∨ i=2 ∨ i=3 := by omega
  rcases choices with rfl|rfl|rfl
  · exact (.inl mem)
  · exact (.inr (.inl mem))
  · exact (.inr (.inr mem))
theorem pickApart1 {p : Nat} (wide : 2 ≤ (backups m p).card) : m.mem false p 2 ∨ m.mem false p 4 ∨ m.mem false p 5 := by
  obtain ⟨i,hit,off⟩ := otherBackup (r := 1) wide
  obtain ⟨rb,mem⟩ := (memBack m p i).mp hit
  change i < 4 at rb
  have choices : i=0 ∨ i=2 ∨ i=3 := by omega
  rcases choices with rfl|rfl|rfl
  · exact (.inl mem)
  · exact (.inr (.inl mem))
  · exact (.inr (.inr mem))
theorem pickApart2 {p : Nat} (wide : 2 ≤ (backups m p).card) : m.mem false p 2 ∨ m.mem false p 3 ∨ m.mem false p 5 := by
  obtain ⟨i,hit,off⟩ := otherBackup (r := 2) wide
  obtain ⟨rb,mem⟩ := (memBack m p i).mp hit
  change i < 4 at rb
  have choices : i=0 ∨ i=1 ∨ i=3 := by omega
  rcases choices with rfl|rfl|rfl
  · exact (.inl mem)
  · exact (.inr (.inl mem))
  · exact (.inr (.inr mem))
theorem pickApart3 {p : Nat} (wide : 2 ≤ (backups m p).card) : m.mem false p 2 ∨ m.mem false p 3 ∨ m.mem false p 4 := by
  obtain ⟨i,hit,off⟩ := otherBackup (r := 3) wide
  obtain ⟨rb,mem⟩ := (memBack m p i).mp hit
  change i < 4 at rb
  have choices : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases choices with rfl|rfl|rfl
  · exact (.inl mem)
  · exact (.inr (.inl mem))
  · exact (.inr (.inr mem))
end Cached8101.EN9
