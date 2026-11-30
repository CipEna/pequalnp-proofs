import PEqualNP.Defs
namespace Cached8101.Cross
structure Counts where
  n0 : Nat
  n1 : Nat
  n2 : Nat
  n3 : Nat
  n4 : Nat
  n5 : Nat
def counts (x y z : Nat) : Counts :=
  let d:=36-(3*x+6*y+10*z)
  let s:=45-(2*d+3*x+4*y+5*z)
  ⟨21-(s+d+x+y+z),s,d,x,y,z⟩
def valid (h : Counts) : Bool := decide (
  h.n0+h.n1+h.n2+h.n3+h.n4+h.n5=21 ∧ h.n1+2*h.n2+3*h.n3+4*h.n4+5*h.n5=45 ∧
  h.n2+3*h.n3+6*h.n4+10*h.n5=36 ∧ (h.n0+h.n2+h.n4=0 ∨ 6≤h.n0+h.n2+h.n4))
def deficit (h : Counts) (t : Nat) := t*h.n0+(t-1)*h.n1+(t-2)*h.n2+(t-3)*h.n3+(t-4)*h.n4
def nineLower (i : Fin 13) : Nat := ![9,12,15,17,19,22,24,27,29,32,35,40,45] i
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem numericEnvelope : ∀x : Fin 13,∀y : Fin 7,∀z : Fin 4, valid (counts x y z)=true →
    ∀i : Fin 13,∃t : Fin 6,nineLower i+deficit (counts x y z) t≤t.val*(9+i.val) := by decide
end Cached8101.Cross
#print axioms Cached8101.Cross.numericEnvelope

