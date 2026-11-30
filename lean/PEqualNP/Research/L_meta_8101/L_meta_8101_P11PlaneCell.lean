import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ParityWindow
namespace Cached8101.Cross.Density
structure Cell where
  floor : Nat
  swap : Bool
  i : Fin 6
  j : Fin 6
deriving Repr
def violates (a b e : Nat) (i j : Fin 6) : Prop :=
  a.choose 2+b*(i.val+1).choose 2+(21-b)*(j.val+1).choose 2 <
    i.val*e+j.val*(5*a-e)
instance (a b e i j) : Decidable (violates a b e i j):=by unfold violates; infer_instance
def rejects (cell : Cell) (a b e : Nat) : Prop :=
  105+e<5*(a+b) ∨ if cell.swap then violates b a e cell.i cell.j else violates a b e cell.i cell.j
instance (cell a b e) : Decidable (rejects cell a b e):=by unfold rejects; split <;> infer_instance
def Valid (cell : Cell) (a b : Nat) : Prop := ∀e : Fin cell.floor,rejects cell a b e
instance (cell a b) : Decidable (Valid cell a b):=by unfold Valid; infer_instance

theorem sound {A B : Finset V} {c} (ap : A⊆sameColor c) (bp : B⊆sameColor (!c)) (cell : Cell)
    (good : Valid cell A.card B.card) : cell.floor≤edges A B:=by
  have comp:=complementEdges ap bp
  have left:=feasibleOf ap bp
  have right:=feasibleOf bp (by simpa only [Bool.not_not] using ap)
  rw [symmetric B A] at right
  by_contra! less
  have bad:=good ⟨edges A B,less⟩
  rcases bad with overlap|tan
  · change 105+edges A B<5*(A.card+B.card) at overlap
    dsimp only at comp; omega
  · change (if cell.swap then violates B.card A.card (edges A B) cell.i cell.j else violates A.card B.card (edges A B) cell.i cell.j) at tan
    split at tan
    · exact (Nat.not_lt_of_ge (right.2 cell.i cell.j)) tan
    · exact (Nat.not_lt_of_ge (left.2 cell.i cell.j)) tan
end Cached8101.Cross.Density
#print axioms Cached8101.Cross.Density.sound
