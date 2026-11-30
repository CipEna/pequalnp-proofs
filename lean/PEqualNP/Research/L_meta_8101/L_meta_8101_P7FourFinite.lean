import PEqualNP.Defs
namespace Cached8101.FullSix
abbrev P := Fin 8
abbrev M := Fin 10
abbrev A := Fin 6
def five (i : Fin 5) : A := ⟨i.val,by omega⟩
def mate (p : P) : M := ⟨p.val,by omega⟩
def line (i : A) : M := ⟨6+i.val%4,by omega⟩
def own (i : Fin 4) : A := ⟨i.val,by omega⟩
theorem capacityCut {α : Type} [DecidableEq α] {T : Finset α} {b : Nat} (X : Finset α)
    (cap : T.card≤b) (size : b<X.card) (sub : X⊆T) : False := by have := Finset.card_le_card sub; omega
end Cached8101.FullSix
