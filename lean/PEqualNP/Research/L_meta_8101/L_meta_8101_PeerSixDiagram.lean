import PEqualNP.Research.L_meta_8101.L_meta_8101_ElevenEightIncidences
namespace Cached8101.PeerSix
abbrev P := Fin 8
abbrev M := Fin 11
abbrev A := Fin 6
def four (u : Fin 5) : A := ⟨u.val,by omega⟩
def free (z : Fin 1) : A := ⟨5+z.val,by omega⟩
def line (u : Fin 5) : M := ⟨6+u.val,by omega⟩
def score (v : Fin 5→Bool) : Nat :=
  (if v 0 then 0 else 16)+(if v 1 then 0 else 8)+(if v 2 then 0 else 4)+(if v 3 then 0 else 2)+(if v 4 then 0 else 1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sortSound : ∀(x y : Fin 5→Bool) (u : Fin 5), score x≤score y → (∀j,u>j → x j=y j) → y u=true → x u=true := by decide
structure Diagram where
  adj : M → Finset P
  hold : A → Finset P
  miss : Fin 1 → Finset P
  degree : ∀ m, m.val<6 → (adj m).card≤3
  rectangle : ∀ m n, m≠n → (adj m ∩ adj n).card≤1
  capacity : ∀ u : Fin 5, (hold (four u)).card ≤ (if u.val<2 then 3 else 1)
  twin : Prop
  peer0 : twin → hold 0 ⊆ adj 7
  peer1 : twin → hold 1 ⊆ adj 6
  onlyOne : ¬twin → (hold 1).card≤1
  lex : ∀ p : P, (next : p.val+1<6) → ∀u : Fin 5,
    (∀ j : Fin 5, j<u → (p∈hold (four j) ↔ (⟨p.val+1,by omega⟩:P)∈hold (four j))) →
    (⟨p.val+1,by omega⟩:P)∈hold (four u) → p∈hold (four u)
  spare : ∀ z, (miss z).card≤1
  width : ∀ p : P, p.val<6 → (Finset.univ.filter fun i => p∈hold i).card≤2
  omits : ∀ p q : P, (hp : p.val<6) → p≠q → q∈adj ⟨p.val,by omega⟩ ∨
    (∃ u, p∈hold (four u) ∧ q∉hold (four u) ∧ q∈adj (line u)) ∨
    ∃ z, p∈hold (free z) ∧ q∈miss z ∧ q∉hold (free z)
theorem capacityCut {α : Type} [DecidableEq α] {T : Finset α} {b : Nat} (X : Finset α)
    (cap : T.card≤b) (size : b<X.card) (sub : X⊆T) : False := by have := Finset.card_le_card sub; omega
def hit (D : Diagram) (p q : P) (u : Fin 5) := p∈D.hold (four u) ∧ q∉D.hold (four u) ∧ q∈D.adj (line u)
def extra (D : Diagram) (p q : P) (z : Fin 1) := p∈D.hold (free z) ∧ q∈D.miss z ∧ q∉D.hold (free z)
theorem row (D : Diagram) (p q : P) (h : p.val<6) (ne : p≠q) :
    q∈D.adj ⟨p.val,by omega⟩ ∨ hit D p q 0 ∨ hit D p q 1 ∨ hit D p q 2 ∨ hit D p q 3 ∨ hit D p q 4 ∨ extra D p q 0 := by
  rcases D.omits p q h ne with j|⟨u,hu⟩|⟨z,hz⟩
  · exact .inl j
  · fin_cases u
    · exact .inr (.inl hu)
    · exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr (.inl hu)))
    · exact .inr (.inr (.inr (.inr (.inl hu))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl hu)))))
  · fin_cases z
    exact .inr (.inr (.inr (.inr (.inr (.inr (hz))))))
end Cached8101.PeerSix
