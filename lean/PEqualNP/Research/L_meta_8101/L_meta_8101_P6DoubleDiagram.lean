import PEqualNP.Research.L_meta_8101.L_meta_8101_P6TenDiagram
namespace Cached8101.NineDouble
abbrev P := Fin 8
abbrev M := Fin 9
abbrev A := Fin 6
def mate (p : P) : M := ⟨p.val,by omega⟩
def first (i : Fin 5) : A := ⟨i.val,by omega⟩
structure Diagram where
  adj : M → Finset P
  hold : A → Finset P
  miss : A → Finset P
  degree : ∀m,(adj m).card≤5
  rectangle : ∀m l : M,m≠l → (adj m ∩ adj l).card≤1
  spare : ∀i : A,3 ≤ i.val → (miss i).card≤1
  owner : (hold 2).card≤1
  pure : ∀p : P,p∈hold 0 ∨ p∈hold 1
  width : ∀p : P,(Finset.univ.filter fun i => p∈hold i).card≤3
  lex : ∀p : P,(h : p.val+1<8) → ∀u : Fin 5, (∀j : Fin 5,j<u → (p∈hold (first j) ↔ (⟨p.val+1,h⟩:P)∈hold (first j))) →
    (⟨p.val+1,h⟩:P)∈hold (first u) → p∈hold (first u)
  omits : ∀p q : P,p≠q → q∈adj (mate p) ∨ ∃i : A,p∈hold i ∧ q∉hold i ∧
    (if i.val<2 then True else if i.val=2 then q∈adj 8 else q∈miss i)
  localizes : ∀p : P,∃i : A,p∈hold i ∧ ∀q : P,q≠p → q∈hold i → q∈adj (mate p)
def hit (D : Diagram) (p q : P) (i : A) := p∈D.hold i ∧ q∉D.hold i ∧
    (if i.val<2 then True else if i.val=2 then q∈D.adj 8 else q∈D.miss i)
def route (D : Diagram) (p : P) (i : A) := p∈D.hold i ∧ ∀q : P,q≠p → q∈D.hold i → q∈D.adj (mate p)
theorem row (D : Diagram) (p q : P) (ne : p≠q) : q∈D.adj (mate p) ∨ hit D p q 0 ∨ hit D p q 1 ∨ hit D p q 2 ∨ hit D p q 3 ∨ hit D p q 4 ∨ hit D p q 5 := by
  rcases D.omits p q ne with yes|⟨i,hi⟩
  · exact .inl yes
  · fin_cases i
    · exact .inr (.inl hi)
    · exact .inr (.inr (.inl hi))
    · exact .inr (.inr (.inr (.inl hi)))
    · exact .inr (.inr (.inr (.inr (.inl hi))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl hi)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr hi)))))
theorem routes (D : Diagram) (p : P) : route D p 0 ∨ route D p 1 ∨ route D p 2 ∨ route D p 3 ∨ route D p 4 ∨ route D p 5 := by
  obtain ⟨i,hi⟩ := D.localizes p
  fin_cases i
  · exact .inl hi
  · exact .inr (.inl hi)
  · exact .inr (.inr (.inl hi))
  · exact .inr (.inr (.inr (.inl hi)))
  · exact .inr (.inr (.inr (.inr (.inl hi))))
  · exact .inr (.inr (.inr (.inr (.inr hi))))
end Cached8101.NineDouble
