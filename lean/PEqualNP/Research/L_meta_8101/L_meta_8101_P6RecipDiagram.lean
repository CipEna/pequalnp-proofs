import PEqualNP.Research.L_meta_8101.L_meta_8101_P6SevenDiagram
namespace Cached8101.RecipSix
abbrev P := Fin 8
abbrev M := Fin 9
abbrev A := Fin 5
def mate (p : P) : M := ⟨p.val,by omega⟩
def line (i : A) : M := ⟨6+i.val%3,by omega⟩
structure Diagram (single thin : Bool) where
  adj : M→Finset P
  hold : A→Finset P
  miss : A→Finset P
  ownMiss : P→Finset P
  degree : ∀m,(adj m).card≤(if m.val<6 then 3 else 5)
  rectangle : ∀m l,m≠l → (adj m ∩ adj l).card≤1
  cross : ∀m,m.val<6 → (adj m ∩ miss 3).card≤1
  aligned : ∀m, ¬miss 3⊆adj m → (adj m ∩ miss 3).card≤1
  spare : ∀i : A,3 ≤ i.val → (miss i).card≤(if thin && decide (i=3) then 5 else 1)
  ownCap : thin=true → ∀p : P,6 ≤ p.val → (ownMiss p).card≤1
  dual : single=true → ∀p : P,p.val<6 → (Finset.univ.filter fun m => p∈adj m).card≤3
  missing : single=false → hold 4=∅ ∧ miss 4=∅
  width : ∀p,(Finset.univ.filter fun i => p∈hold i).card≤2
  lex : ∀p : P,(h : p.val+1<6) → ∀u : A, (∀j : A,j<u → (p∈hold j ↔ (⟨p.val+1,by omega⟩:P)∈hold j)) →
    (⟨p.val+1,by omega⟩:P)∈hold u → p∈hold u
  omits : ∀p q : P,p≠q → (if p.val<6 then q∈adj (mate p) else q∈ownMiss p) ∨
    ∃i : A,p∈hold i ∧ q∉hold i ∧ (if i.val<3 then q∈adj (line i) else q∈miss i)
  localizes : ∀p : P,p.val<6 → ∃i : A,p∈hold i ∧ ∀q : P,q≠p → q∈hold i → q∈adj (mate p)
variable {a b} (D : Diagram a b)
def hit (p q : P) (i : A) := p∈D.hold i ∧ q∉D.hold i ∧ (if i.val<3 then q∈D.adj (line i) else q∈D.miss i)
def route (p : P) (i : A) := p∈D.hold i ∧ ∀q : P,q≠p → q∈D.hold i → q∈D.adj (mate p)
theorem row (p q : P) (ne : p≠q) : (if p.val<6 then q∈D.adj (mate p) else q∈D.ownMiss p) ∨
    hit D p q 0 ∨ hit D p q 1 ∨ hit D p q 2 ∨ hit D p q 3 ∨ hit D p q 4 := by
  rcases D.omits p q ne with yes|⟨i,h⟩
  · exact .inl yes
  · fin_cases i
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr h))))
theorem routes (p : P) (hp : p.val<6) : route D p 0 ∨ route D p 1 ∨ route D p 2 ∨ route D p 3 ∨ route D p 4 := by
  obtain ⟨i,h⟩ := D.localizes p hp
  fin_cases i
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))
end Cached8101.RecipSix
