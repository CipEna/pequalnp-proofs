import PEqualNP.Defs
namespace Cached8101.M6
structure Model where
  edge : Fin 6 → Fin 6 → Prop
  mem : Bool → Fin 6 → Fin 4 → Prop
  pure : Bool → Fin 6 → Fin 4 → Prop
  loc : Bool → Fin 6 → Fin 4 → Prop
  closed : Bool → Fin 4 → Prop

def adj (m : Model) (d : Bool) (p q : Fin 6) := if d then m.edge q p else m.edge p q
def canOmit (m : Model) (d : Bool) (p q : Fin 6) (r : Fin 4) :=
  m.mem d p r ∧ ¬ m.mem d q r ∧ ∀ y, m.mem (!d) y r → adj m d q y
noncomputable def neighbors (m : Model) (d : Bool) (p : Fin 6) := by
  classical
  exact Finset.univ.filter (adj m d p)

structure Rules (m : Model) : Prop where
  rect : ∀ (p q x y : Fin 6), p ≠ q → x ≠ y → ¬m.edge p x ∨ ¬m.edge p y ∨ ¬m.edge q x ∨ ¬m.edge q y
  reserved : ∀ p, (¬m.mem false p 1) ∧ ¬m.mem true p 0
  purehit : ∀ d p r, m.pure d p r → m.mem d p r
  pureabs : ∀ d p r y, m.pure d p r → ¬m.mem (!d) y r
  purity : ∀ d p, ∃ r, m.pure d p r
  localize : ∀ d p, ∃ r, m.loc d p r
  self : ∀ d p r, m.loc d p r → m.mem d p r
  avoid : ∀ d p r, m.loc d p r → ¬m.mem (!d) p r
  near : ∀ d p q r, q ≠ p → m.loc d p r → m.mem d q r → adj m d q p
  row : ∀ d p q, q ≠ p → adj m d q p ∨ ∃ r, canOmit m d p q r
  reservedClosed : m.closed false 1 ∧ m.closed true 0
  pureClosed : ∀ d p r, m.pure d p r → m.closed (!d) r
  pairClosed : ∀ d r p q x, p ≠ q → x ≠ p → x ≠ q → m.loc d p r → m.loc d q r → m.mem d x r → m.closed d r
  exterior : ∀ d p r, (∀ t, m.closed (!d) t) → (∀ t, m.mem d p t → t = r) → 3 ≤ (neighbors m d p).card
end Cached8101.M6

