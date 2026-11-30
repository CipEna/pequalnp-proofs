import PEqualNP.Research.L_meta_8101.L_meta_8101_P6TenDiagram
namespace Cached8101.NineLow
abbrev P := Fin 8
abbrev M := Fin 9
abbrev A := Fin 6
def mate (p : P) : M := ⟨p.val,by omega⟩
def first (i : Fin 5) : A := ⟨i.val,by omega⟩
def cut (k : Nat) := 2+(9-k)
def line (k : Nat) (i : A) : M := ⟨(k+(i.val-2))%9,by omega⟩
structure Diagram (k : Nat) where
  adj : M → Finset P
  hold : A → Finset P
  miss : A → Finset P
  ownMiss : P→Finset P
  ownSmall : ∀p : P,k ≤ p.val → (ownMiss p).card≤1
  degree : ∀m,(adj m).card≤5
  rectangle : ∀m l : M,m≠l → (adj m ∩ adj l).card≤1
  spare : ∀i : A,cut k ≤ i.val → (miss i).card≤1
  owner : ∀i : A,2 ≤ i.val → i.val<cut k → (hold i).card≤1
  pure : ∀p : P,p∈hold 0 ∨ p∈hold 1
  width : ∀p : P,(Finset.univ.filter fun i => p∈hold i).card≤3
  lex : ∀p : P,(h : p.val+1<8) → p.val+1<k → ∀u : Fin 5, (∀j : Fin 5,j<u → (p∈hold (first j) ↔ (⟨p.val+1,h⟩:P)∈hold (first j))) →
    (⟨p.val+1,h⟩:P)∈hold (first u) → p∈hold (first u)
  omits : ∀p q : P,p≠q → (if p.val<k then q∈adj (mate p) else q∈ownMiss p) ∨ ∃i : A,p∈hold i ∧ q∉hold i ∧
    (if i.val<2 then True else if i.val<cut k then q∈adj (line k i) else q∈miss i)
  localizes : ∀p : P,p.val<k → ∃i : A,p∈hold i ∧ ∀q : P,q≠p → q∈hold i → q∈adj (mate p)
def hit {k} (D : Diagram k) (p q : P) (i : A) := p∈D.hold i ∧ q∉D.hold i ∧
    (if i.val<2 then True else if i.val<cut k then q∈D.adj (line k i) else q∈D.miss i)
def route {k} (D : Diagram k) (p : P) (i : A) := p∈D.hold i ∧ ∀q : P,q≠p → q∈D.hold i → q∈D.adj (mate p)
theorem row {k} (D : Diagram k) (p q : P) (ne : p≠q) : (if p.val<k then q∈D.adj (mate p) else q∈D.ownMiss p) ∨ hit D p q 0 ∨ hit D p q 1 ∨ hit D p q 2 ∨ hit D p q 3 ∨ hit D p q 4 ∨ hit D p q 5 := by
  rcases D.omits p q ne with yes|⟨i,hi⟩
  · exact .inl yes
  · fin_cases i
    · exact .inr (.inl hi)
    · exact .inr (.inr (.inl hi))
    · exact .inr (.inr (.inr (.inl hi)))
    · exact .inr (.inr (.inr (.inr (.inl hi))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl hi)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr hi)))))
theorem routes {k} (D : Diagram k) (p : P) (hp : p.val<k) : route D p 0 ∨ route D p 1 ∨ route D p 2 ∨ route D p 3 ∨ route D p 4 ∨ route D p 5 := by
  obtain ⟨i,hi⟩ := D.localizes p hp
  fin_cases i
  · exact .inl hi
  · exact .inr (.inl hi)
  · exact .inr (.inr (.inl hi))
  · exact .inr (.inr (.inr (.inl hi)))
  · exact .inr (.inr (.inr (.inr (.inl hi))))
  · exact .inr (.inr (.inr (.inr (.inr hi))))
end Cached8101.NineLow
