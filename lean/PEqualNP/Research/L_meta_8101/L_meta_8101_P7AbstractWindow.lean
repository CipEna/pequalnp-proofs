import PEqualNP.Research.L_meta_8101.L_meta_8101_P7NineEnvelopeTable
namespace Cached8101.Cross
set_option maxHeartbeats 500000
private theorem supportNum (k h : Nat→Nat) (n e : Nat) (t : Fin 6)
    (mass : k 0+k 1+k 2+k 3+k 4+k 5=n) (deg : k 1+2*k 2+3*k 3+4*k 4+5*k 5=e)
    (sub : ∀d,k d≤h d) :
    t.val*n≤e+(t.val*h 0+(t.val-1)*h 1+(t.val-2)*h 2+(t.val-3)*h 3+(t.val-4)*h 4) := by
  have x0:=sub 0; have x1:=sub 1; have x2:=sub 2; have x3:=sub 3; have x4:=sub 4
  fin_cases t
  · change 0*n≤e+(0*h 0+0*h 1+0*h 2+0*h 3+0*h 4); omega
  · change 1*n≤e+(1*h 0+0*h 1+0*h 2+0*h 3+0*h 4); omega
  · change 2*n≤e+(2*h 0+1*h 1+0*h 2+0*h 3+0*h 4); omega
  · change 3*n≤e+(3*h 0+2*h 1+1*h 2+0*h 3+0*h 4); omega
  · change 4*n≤e+(4*h 0+3*h 1+2*h 2+1*h 3+0*h 4); omega
  · change 5*n≤e+(5*h 0+4*h 1+3*h 2+2*h 3+1*h 4); omega
theorem histWindow (h k : Nat→Nat) (n e : Nat) (i : Fin 13) (b : n=9+i.val)
    (info : h 0+h 1+h 2+h 3+h 4+h 5=21 ∧ h 1+2*h 2+3*h 3+4*h 4+5*h 5=45 ∧ h 2+3*h 3+6*h 4+10*h 5=36)
    (selected : k 0+k 1+k 2+k 3+k 4+k 5=n ∧ k 1+2*k 2+3*k 3+4*k 4+5*k 5=e)
    (sign : h 0+h 2+h 4=0 ∨ 6≤h 0+h 2+h 4) (sub : ∀d,k d≤h d) : nineLower i≤e := by
  let C := counts (h 3) (h 4) (h 5)
  have v2 : C.n2=h 2 := by change 36-(3*h 3+6*h 4+10*h 5)=h 2; omega
  have v1 : C.n1=h 1 := by change 45-(2*C.n2+3*h 3+4*h 4+5*h 5)=h 1; rw [v2]; omega
  have v0 : C.n0=h 0 := by change 21-(C.n1+C.n2+h 3+h 4+h 5)=h 0; rw [v1,v2]; omega
  have ok : valid C=true := by
    apply decide_eq_true
    change C.n0+C.n1+C.n2+h 3+h 4+h 5=21 ∧ C.n1+2*C.n2+3*h 3+4*h 4+5*h 5=45 ∧ C.n2+3*h 3+6*h 4+10*h 5=36 ∧ (C.n0+C.n2+h 4=0 ∨ 6≤C.n0+C.n2+h 4)
    rw [v0,v1,v2]
    exact ⟨info.1,info.2.1,info.2.2,sign⟩
  obtain ⟨t,lo⟩ := numericEnvelope ⟨h 3,by omega⟩ ⟨h 4,by omega⟩ ⟨h 5,by omega⟩ ok i
  have x0 := sub 0; have x1 := sub 1; have x2 := sub 2; have x3 := sub 3; have x4 := sub 4
  have support : t.val*n≤e+deficit C t := by
    unfold deficit
    rw [v0,v1,v2]; change t.val*n≤e+(t.val*h 0+(t.val-1)*h 1+(t.val-2)*h 2+(t.val-3)*h 3+(t.val-4)*h 4)
    exact supportNum k h n e t selected.1 selected.2 sub
  change nineLower i+deficit C t≤t.val*(9+i.val) at lo
  rw [←b] at lo
  exact Nat.le_of_add_le_add_right (lo.trans support)
end Cached8101.Cross
#print axioms Cached8101.Cross.histWindow
