import PEqualNP.Research.L_meta_8101.L_meta_8101_PeerSixDiagram
namespace Cached8101.NineOneProjection
abbrev P := Fin 8
abbrev M := Fin 10
abbrev A := Fin 5
def line (i : A) : M := ⟨8+i.val%2,by omega⟩
def mate (i : P) : M := ⟨i.val,by omega⟩
structure Diagram (n : Nat) where
  adj : M → Finset P
  hold : A → Finset P
  miss : A → Finset P
  degree : ∀p : P,(adj (mate p)).card≤3
  rectangle : ∀m l : M,m≠l → (m.val<8 ∨ l.val<8) → (adj m ∩ adj l).card≤1
  spare : ∀i : A,n ≤ i.val → (miss i).card≤1
  width : ∀p : P,(Finset.univ.filter fun i => p∈hold i).card≤2
  lex : ∀p : P,(h : p.val+1<8) → ∀u : A, (∀j : A,j<u → (p∈hold j ↔ (⟨p.val+1,h⟩:P)∈hold j)) →
    (⟨p.val+1,h⟩:P)∈hold u → p∈hold u
  omits : ∀p q : P,p≠q → q∈adj (mate p) ∨ ∃i : A,p∈hold i ∧ q∉hold i ∧
    (if i.val<n then q∈adj (line i) else q∈miss i)
def hit {n} (D : Diagram n) (p q : P) (i : A) := p∈D.hold i ∧ q∉D.hold i ∧ q∈D.adj (line i)
def extra {n} (D : Diagram n) (p q : P) (i : A) := p∈D.hold i ∧ q∉D.hold i ∧ q∈D.miss i
theorem row2 (D : Diagram 2) (p q : P) (ne : p≠q) : q∈D.adj (mate p) ∨ hit D p q 0 ∨ hit D p q 1 ∨ extra D p q 2 ∨ extra D p q 3 ∨ extra D p q 4 := by
  rcases D.omits p q ne with yes|⟨i,hi⟩
  · exact .inl yes
  · fin_cases i
    · exact (.inr (.inl hi))
    · exact (.inr (.inr (.inl hi)))
    · exact (.inr (.inr (.inr (.inl hi))))
    · exact (.inr (.inr (.inr (.inr (.inl hi)))))
    · exact (.inr (.inr (.inr (.inr (.inr hi)))))
theorem row3 (D : Diagram 3) (p q : P) (ne : p≠q) : q∈D.adj (mate p) ∨ hit D p q 0 ∨ hit D p q 1 ∨ hit D p q 2 ∨ extra D p q 3 ∨ extra D p q 4 := by
  rcases D.omits p q ne with yes|⟨i,hi⟩
  · exact .inl yes
  · fin_cases i
    · exact (.inr (.inl hi))
    · exact (.inr (.inr (.inl hi)))
    · exact (.inr (.inr (.inr (.inl hi))))
    · exact (.inr (.inr (.inr (.inr (.inl hi)))))
    · exact (.inr (.inr (.inr (.inr (.inr hi)))))
end Cached8101.NineOneProjection
