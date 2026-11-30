import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenQueryModel

namespace Cached8101.SevenCore

theorem availableSupplies {m : Model} {s : Fin 12} {d : Bool} {t p : Fin 7}
    (hit : side m s d p) (ok : ∀ d' v, side m s d' v → inside m d t d' v) :
    own m d t p ∨ ∃ r, via m d t p r := by
  fin_cases s
  · cases d
    · have pe : p = (0 : Fin 7) := Fin.ext hit
      subst p
      left
      exact ok true 0 rfl
    · have pe : p = (0 : Fin 7) := Fin.ext hit
      subst p
      left
      exact ok false 0 rfl
  · cases d
    · have pe : p = (1 : Fin 7) := Fin.ext hit
      subst p
      left
      exact ok true 1 rfl
    · have pe : p = (1 : Fin 7) := Fin.ext hit
      subst p
      left
      exact ok false 1 rfl
  · cases d
    · have pe : p = (2 : Fin 7) := Fin.ext hit
      subst p
      left
      exact ok true 2 rfl
    · have pe : p = (2 : Fin 7) := Fin.ext hit
      subst p
      left
      exact ok false 2 rfl
  · cases d
    · have pe : p = (3 : Fin 7) := Fin.ext hit
      subst p
      left
      exact ok true 3 rfl
    · have pe : p = (3 : Fin 7) := Fin.ext hit
      subst p
      left
      exact ok false 3 rfl
  · cases d
    · have pe : p = (4 : Fin 7) := Fin.ext hit
      subst p
      left
      intro y hy
      exact ok true y hy
    · refine Or.inr ⟨0,hit,?_,?_⟩
      · intro bad
        exact (show t ≠ t from ok true t bad) rfl
      · exact ok false 4 rfl
  · cases d
    · have pe : p = (5 : Fin 7) := Fin.ext hit
      subst p
      left
      intro y hy
      exact ok true y hy
    · refine Or.inr ⟨1,hit,?_,?_⟩
      · intro bad
        exact (show t ≠ t from ok true t bad) rfl
      · exact ok false 5 rfl
  · cases d
    · have pe : p = (6 : Fin 7) := Fin.ext hit
      subst p
      left
      intro y hy
      exact ok true y hy
    · refine Or.inr ⟨2,hit,?_,?_⟩
      · intro bad
        exact (show t ≠ t from ok true t bad) rfl
      · exact ok false 6 rfl
  · cases d
    · refine Or.inr ⟨0,hit,?_,?_⟩
      · intro bad
        exact (show t ≠ t from ok false t bad) rfl
      · exact ok true 4 rfl
    · have pe : p = (4 : Fin 7) := Fin.ext hit
      subst p
      left
      intro y hy
      exact ok false y hy
  · cases d
    · refine Or.inr ⟨1,hit,?_,?_⟩
      · intro bad
        exact (show t ≠ t from ok false t bad) rfl
      · exact ok true 5 rfl
    · have pe : p = (5 : Fin 7) := Fin.ext hit
      subst p
      left
      intro y hy
      exact ok false y hy
  · cases d
    · refine Or.inr ⟨2,hit,?_,?_⟩
      · intro bad
        exact (show t ≠ t from ok false t bad) rfl
      · exact ok true 6 rfl
    · have pe : p = (6 : Fin 7) := Fin.ext hit
      subst p
      left
      intro y hy
      exact ok false y hy
  · cases d
    · exact ((show t ≠ t from ok false t rfl) rfl).elim
    · exact Bool.noConfusion hit
  · cases d
    · exact Bool.noConfusion hit
    · exact ((show t ≠ t from ok true t rfl) rfl).elim

end Cached8101.SevenCore
#print axioms Cached8101.SevenCore.availableSupplies
