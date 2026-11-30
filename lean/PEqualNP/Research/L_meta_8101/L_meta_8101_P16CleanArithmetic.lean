import PEqualNP.Research.L_meta_8101.L_meta_8101_P16BareRows
namespace Cached8101.Cross.BlockBudget.Bare16
set_option maxHeartbeats 3000000
def cleanFact (a:BRow):Prop:=a.t≤3 ∧ a.t≤a.g ∧ (0<a.t → a.g+a.b≤4)
theorem cleanFactOf {u D q} (v:loc 8 u D q) (y:D.y=0):cleanFact q:=by
  obtain ⟨_,_,_,tg,_,_,_,_,_,c2,d,_,_,_⟩:=v
  rw [y,Nat.add_zero] at tg;exact ⟨by by_contra! high;have :=c2 (by omega);omega,tg,d⟩
theorem cleanFour {a b c d:BRow}
    (A:cleanFact a) (B:cleanFact b) (C:cleanFact c) (D:cleanFact d)
    (T:a.t+b.t+c.t+d.t=8) (G:8≤a.g+b.g+c.g) (F:2≤a.b+b.b+c.b)
    (X:xx a+xx b+xx c≤2) (Z:ez a+ez b+ez c+ez d≤12):False:=by
  obtain ⟨ha,ag,ac⟩:=A;obtain ⟨hb,bg,bc⟩:=B;obtain ⟨hc,cg,cc⟩:=C;obtain ⟨hd,dg,dc⟩:=D
  unfold ez ce at Z;rw [Nat.min_eq_left ag,Nat.min_eq_left bg,Nat.min_eq_left cg,Nat.min_eq_left dg] at Z
  unfold xx at X
  have small {n:Nat} (hn:n≤3): n=0 ∨ n=1 ∨ n=2 ∨ n=3:=by omega
  rcases small ha with a|a|a|a <;> rcases small hb with b|b|b|b <;> rcases small hc with c|c|c|c <;>
    rcases small hd with d|d|d|d <;> simp only [a,b,c,d] at T <;> try contradiction
  all_goals simp only [a,b,c,d] at ac bc cc dc ag bg cg dg X Z
  all_goals omega
end Cached8101.Cross.BlockBudget.Bare16
#print axioms Cached8101.Cross.BlockBudget.Bare16.cleanFour
