import PEqualNP.Research.L_meta_8101.L_meta_8101_P16BareRows
namespace Cached8101.Cross.BlockBudget.Bare16
set_option maxHeartbeats 2400000
def richFact (a:BRow):Prop:=
  a.t≤3 ∧ (a.t=3 → 2≤a.g ∧ a.g≤3 ∧ a.b=0 ∧ 4≤ez a ∧ (3≤a.g → 6≤ez a)) ∧
  (a.t=2 → 1≤a.g ∧ a.b≤1 ∧ (1≤a.b → a.g≤2) ∧ 1≤ez a ∧ (2≤a.g → 2≤ez a))
instance (a:BRow):Decidable (richFact a):=by unfold richFact;infer_instance
theorem arithmeticFact {D q} (v:loc 7 4 D q) (y:D.y=1):richFact q:=by
  obtain ⟨tk,gk,bk,tg,cl⟩:=v
  obtain ⟨_,_,_,_,c1,c2,_,_,c5,c6⟩:=cl
  rw [y] at tg
  exact (by decide +kernel : ∀t g:Fin 8,∀b:Fin 5,t.val≤g.val+1 →
    (2≤t.val → g.val+b.val≤1+(2-(t.val-g.val))) → (2≤g.val+b.val → t.val≤1+(2-b.val)) →
    (0<g.val → t.val≤4) → (0<b.val → t.val≤3) → richFact ⟨t,g,b⟩)
    ⟨q.t,by omega⟩ ⟨q.g,by omega⟩ ⟨q.b,by omega⟩ tg c1 c2 c5 c6
theorem richFirst {p q r:BRow} (pg:richFact p) (qg:richFact q) (rg:richFact r)
    (total:p.t+q.t+r.t=7) (g:6≤p.g+q.g+r.g) (b:2≤p.b+q.b+r.b)
    (z:ez p+ez q+ez r≤8 ∨ (ez p+ez q+ez r≤9 ∧ xx p+xx q+xx r≤3)):2≤p.g:=by
  obtain ⟨pt,p3,p2⟩:=pg;obtain ⟨qt,q3,q2⟩:=qg;obtain ⟨rt,r3,r2⟩:=rg
  by_contra! bad
  have pl:p.t≤2:=by by_contra! high;have :=p3 (by omega);omega
  rcases (show p.t=1 ∧ q.t=3 ∧ r.t=3 ∨ p.t=2 ∧ q.t=2 ∧ r.t=3 ∨ p.t=2 ∧ q.t=3 ∧ r.t=2 by omega) with ⟨_,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩
  · have hq:=q3 q;have hr:=r3 r;omega
  · have hp:=p2 p;have hq:=q2 q;have hr:=r3 r
    unfold xx at z;rw [p,q,r] at z;omega
  · have hp:=p2 p;have hq:=q3 q;have hr:=r2 r
    unfold xx at z;rw [p,q,r] at z;omega
end Cached8101.Cross.BlockBudget.Bare16
#print axioms Cached8101.Cross.BlockBudget.Bare16.richFirst
