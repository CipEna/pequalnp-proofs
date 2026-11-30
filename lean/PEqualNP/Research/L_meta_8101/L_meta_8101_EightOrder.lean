import PEqualNP.Defs
namespace Cached8101.EightSquare

def table (a b c d : Fin 4) := ([a,b,c,d,0,1,2,3] : List (Fin 4)).eraseDups
def renamed (a b c d r : Fin 4) : Fin 4 := (table a b c d)[r.val]?.getD 0
def index (a b c d p : Fin 4) : Fin 4 := Fin.ofNat 4 ((table a b c d).idxOf (![a,b,c,d] p))

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
theorem finiteOrder : ∀ a b c d : Fin 4,
    (∀ r s : Fin 4, renamed a b c d r = renamed a b c d s → r = s) ∧
    (∀ p : Fin 4, renamed a b c d (index a b c d p) = ![a,b,c,d] p) ∧
    (∀ p : Fin 4, ∀ r : Fin 3, (index a b c d p).val = r.val+1 →
      ∃ t : Fin 4, t < p ∧ (index a b c d t).val = r.val) := by decide

theorem orderChoices (g : Fin 4 → Fin 4) :
    ∃ (b : Equiv.Perm (Fin 4)) (pick : Fin 4 → Fin 4),
      (∀ p, b (pick p) = g p) ∧
      (∀ p : Fin 4, ∀ r : Fin 3, (pick p).val = r.val+1 →
        ∃ t : Fin 4, t < p ∧ (pick t).val = r.val) := by
  classical
  obtain ⟨inj,agrees,ordered⟩ := finiteOrder (g 0) (g 1) (g 2) (g 3)
  let b := Equiv.ofBijective (renamed (g 0) (g 1) (g 2) (g 3))
    ((Finite.injective_iff_bijective).mp (fun {_ _} e => inj _ _ e))
  refine ⟨b,_,?_,ordered⟩
  intro p
  exact (agrees p).trans (by fin_cases p <;> rfl)
end Cached8101.EightSquare
#print axioms Cached8101.EightSquare.orderChoices
