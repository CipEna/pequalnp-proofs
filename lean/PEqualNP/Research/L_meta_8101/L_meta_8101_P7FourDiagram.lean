import PEqualNP.Research.L_meta_8101.L_meta_8101_P7FourFinite
namespace Cached8101.FullSix
structure Diagram (mode : Nat) (single : Bool) where
  adj : M → Finset P
  hold : A → Finset P
  miss : A → Finset P
  ownMiss : P → Finset P
  degree : ∀m,(adj m).card≤(if m.val<6 then 3 else 5)
  rectangle : ∀m l,m≠l → (adj m ∩ adj l).card≤1
  spare : ∀ (i : A), (4 ≤ i.val) → (mode≠1 ∨ i≠4) → (miss i).card≤1
  anchor : mode=1 → miss 4 ⊆ adj 6
  others : mode≠0 → ∀i : Fin 4,i≠0 → (hold (own i)).card≤1
  ownCap : mode≠2 → ∀ (p : P), (6 ≤ p.val) → (ownMiss p).card≤1
  dual : single=true → ∀p : P,p.val<6 → (Finset.univ.filter fun m => p∈adj m).card≤3
  missing : single=false → hold 5=∅
  demand : mode=0 → ∀p : P, ∃i : Fin 4,p∈hold (own i)
  width : ∀p,(Finset.univ.filter fun i => p∈hold i).card≤2
  lex : ∀p : P,(h : p.val+1<6) → ∀u : Fin 5, (∀j : Fin 5,j<u → (p∈hold (five j) ↔ (⟨p.val+1,by omega⟩:P)∈hold (five j))) →
    (⟨p.val+1,by omega⟩:P)∈hold (five u) → p∈hold (five u)
  sortedOwners : mode=0 → ∀i j : Fin 4, j.val=i.val+1 →
    (6∈hold (own j) → 6∈hold (own i)) ∧ ((6∈hold (own i) ↔ 6∈hold (own j)) → 7∈hold (own j) → 7∈hold (own i))
  omits : ∀p q : P,p≠q → (if p.val<6 then q∈adj (mate p) else q∈ownMiss p) ∨
    ∃i : A,p∈hold i ∧ q∉hold i ∧ (if i.val<4 then q∈adj (line i) else q∈miss i)
  localizes : ∀p : P,p.val<6 → ∃i : A,p∈hold i ∧ ∀q : P,q≠p → q∈hold i → q∈adj (mate p)
variable {a b} (D : Diagram a b)
def hit (p q : P) (i : A) := p∈D.hold i ∧ q∉D.hold i ∧ (if i.val<4 then q∈D.adj (line i) else q∈D.miss i)
def route (p : P) (i : A) := p∈D.hold i ∧ ∀q : P,q≠p → q∈D.hold i → q∈D.adj (mate p)
theorem row (p q : P) (ne : p≠q) : (if p.val<6 then q∈D.adj (mate p) else q∈D.ownMiss p) ∨
    hit D p q 0 ∨ hit D p q 1 ∨ hit D p q 2 ∨ hit D p q 3 ∨ hit D p q 4 ∨ hit D p q 5 := by
  rcases D.omits p q ne with yes|⟨i,h⟩
  · exact .inl yes
  · right; fin_cases i <;> first | exact .inl h | exact .inr (.inl h) | exact .inr (.inr (.inl h)) | exact .inr (.inr (.inr (.inl h))) | exact .inr (.inr (.inr (.inr (.inl h)))) | exact .inr (.inr (.inr (.inr (.inr h))))
theorem routes (p : P) (hp : p.val<6) : route D p 0 ∨ route D p 1 ∨ route D p 2 ∨ route D p 3 ∨ route D p 4 ∨ route D p 5 := by
  obtain ⟨i,h⟩ := D.localizes p hp
  fin_cases i <;> first | exact .inl h | exact .inr (.inl h) | exact .inr (.inr (.inl h)) | exact .inr (.inr (.inr (.inl h))) | exact .inr (.inr (.inr (.inr (.inl h)))) | exact .inr (.inr (.inr (.inr (.inr h))))
theorem demandRow (z : a=0) (p : P) : p∈D.hold 0 ∨ p∈D.hold 1 ∨ p∈D.hold 2 ∨ p∈D.hold 3 := by
  obtain ⟨i,h⟩ := D.demand z p
  fin_cases i <;> first | exact .inl h | exact .inr (.inl h) | exact .inr (.inr (.inl h)) | exact .inr (.inr (.inr h))
end Cached8101.FullSix
