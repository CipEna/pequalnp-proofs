import PEqualNP.Research.L_meta_8101.L_meta_8101_ElevenEightIncidences
namespace Cached8101.PeerSeven
abbrev P := Fin 8
abbrev M := Fin 11
abbrev A := Fin 6
def four (u : Fin 4) : A := ⟨u.val,by omega⟩
def free (z : Fin 2) : A := ⟨4+z.val,by omega⟩
def line (u : Fin 4) : M := ⟨7+u.val,by omega⟩
structure Diagram where
  adj : M → Finset P
  hold : A → Finset P
  miss : Fin 2 → Finset P
  degree : ∀ m, m.val<7 → (adj m).card≤3
  rectangle : ∀ m n, m≠n → (adj m ∩ adj n).card≤1
  capacity : ∀ u : Fin 4, (hold (four u)).card ≤ (if u.val<2 then 3 else 1)
  peer0 : hold 0 ⊆ adj 8
  peer1 : hold 1 ⊆ adj 7
  spare : ∀ z, (miss z).card≤1
  width : ∀ p : P, p.val<7 → (Finset.univ.filter fun i => p∈hold i).card≤2
  omits : ∀ p q : P, (hp : p.val<7) → p≠q → q∈adj ⟨p.val,by omega⟩ ∨
    (∃ u, p∈hold (four u) ∧ q∉hold (four u) ∧ q∈adj (line u)) ∨
    ∃ z, p∈hold (free z) ∧ q∈miss z ∧ q∉hold (free z)
theorem capacityCut {α : Type} [DecidableEq α] {T : Finset α} {b : Nat} (X : Finset α)
    (cap : T.card≤b) (size : b<X.card) (sub : X⊆T) : False := by have := Finset.card_le_card sub; omega
def hit (D : Diagram) (p q : P) (u : Fin 4) := p∈D.hold (four u) ∧ q∉D.hold (four u) ∧ q∈D.adj (line u)
def extra (D : Diagram) (p q : P) (z : Fin 2) := p∈D.hold (free z) ∧ q∈D.miss z ∧ q∉D.hold (free z)
theorem row (D : Diagram) (p q : P) (h : p.val<7) (ne : p≠q) :
    q∈D.adj ⟨p.val,by omega⟩ ∨ hit D p q 0 ∨ hit D p q 1 ∨ hit D p q 2 ∨ hit D p q 3 ∨ extra D p q 0 ∨ extra D p q 1 := by
  rcases D.omits p q h ne with j|⟨u,hu⟩|⟨z,hz⟩
  · exact .inl j
  · fin_cases u
    · exact .inr (.inl hu)
    · exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr (.inl hu)))
    · exact .inr (.inr (.inr (.inr (.inl hu))))
  · fin_cases z
    · exact .inr (.inr (.inr (.inr (.inr (.inl hz)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (hz))))))
end Cached8101.PeerSeven
