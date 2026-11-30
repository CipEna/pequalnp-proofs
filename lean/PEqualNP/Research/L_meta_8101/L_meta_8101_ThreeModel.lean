import PEqualNP.Defs
namespace Cached8101.ThreeBackup

structure Model where
  edge : Fin 8 → Fin 7 → Prop
  client : Fin 8 → Fin 3 → Prop

def tagP (i : Fin 4) : Fin 8 := i.castLE (by decide)
def tagL (i : Fin 4) : Fin 7 := i.castLE (by decide)
def extra (i : Fin 3) : Fin 7 := ⟨4+i.val,by omega⟩
def via (m : Model) (t : Fin 8) (p : Fin 4) (r : Fin 3) :=
  m.client (tagP p) r ∧ ¬m.client t r ∧ m.edge t (extra r)
def good (m : Model) (p : Fin 4) (r : Fin 3) :=
  m.client (tagP p) r ∧ ∀ t, t ≠ tagP p → m.client t r → m.edge t (tagL p)

structure Conditions (m : Model) : Prop where
  square : ∀ p q a b, p ≠ q → a ≠ b →
    ¬m.edge p a ∨ ¬m.edge p b ∨ ¬m.edge q a ∨ ¬m.edge q b
  supply : ∀ t a, t ≠ tagP a → m.edge t (tagL a) ∨ ∃ r, via m t a r
  located : ∀ a, ∃ r, good m a r
  incoming : ∀ t, ∃ r, m.client t r

theorem three {p : Fin 3 → Prop} (h : ∃ r,p r) : p 0 ∨ p 1 ∨ p 2 := by
  obtain ⟨r,hr⟩ := h
  fin_cases r <;> tauto
end Cached8101.ThreeBackup
