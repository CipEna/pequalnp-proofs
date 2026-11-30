import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Signature
namespace Cached8101.Cross.BlockBudget.Owners20.Single
set_option maxHeartbeats 16000000
set_option maxRecDepth 80000
structure Row where
  n:Nat
  h:Nat
  v:Nat
deriving DecidableEq,Repr
def law (u:Row):Prop:=u.n≤3 ∧ u.h≤8 ∧ u.v≤1 ∧ u.n≤u.h ∧
 (0<u.n → u.h+u.v≤6) ∧ (2≤u.n → u.h+u.v≤3)
def score (a b d e:Row):Signature:=
  ⟨a.h+b.h+d.h,a.v+b.v+d.v,a.h*a.v+b.h*b.v+d.h*d.v,
   a.h*(a.h-1)+b.h*(b.h-1)+d.h*(d.h-1),e.h,e.v⟩
def fit (D:Caps) (a b d e:Row):Prop:=
 a.n+b.n+d.n+e.n=8 ∧ 8≤a.h+b.h+d.h ∧ 1≤a.v+b.v+d.v ∧
 a.n*(a.h-1)+b.n*(b.h-1)+d.n*(d.h-1)+e.n*(e.h-1)≤D.z ∧
 a.n*a.v+b.n*b.v+d.n*d.v+e.n*e.v≤D.x
instance (D a b d e):Decidable (fit D a b d e):=by unfold fit;infer_instance
def pool : Nat→List Row
| 0 => (List.range 9).flatMap fun h=>[⟨0,h,0⟩,⟨0,h,1⟩]
| 1 => [⟨1,1,0⟩,⟨1,1,1⟩,⟨1,2,0⟩,⟨1,2,1⟩,⟨1,3,0⟩,⟨1,3,1⟩,⟨1,4,0⟩,⟨1,4,1⟩,⟨1,5,0⟩,⟨1,5,1⟩,⟨1,6,0⟩]
| 2 => [⟨2,2,0⟩,⟨2,2,1⟩,⟨2,3,0⟩]
| 3 => [⟨3,3,0⟩]
| _ => []
theorem ofLaw {u:Row} (ok:law u):u∈pool u.n:=by
  rcases u with ⟨n,h,v⟩;obtain ⟨nc,hc,vc,lh,one,two⟩:=ok
  exact (by decide +kernel : ∀n:Fin 4,∀h:Fin 9,∀v:Fin 2,n.val≤h.val →
    (0<n.val → h.val+v.val≤6) → (2≤n.val → h.val+v.val≤3) → (⟨n.val,h.val,v.val⟩:Row)∈pool n.val)
    ⟨n,Nat.lt_succ_of_le nc⟩ ⟨h,Nat.lt_succ_of_le hc⟩ ⟨v,Nat.lt_succ_of_le vc⟩ lh one two
def scan (D:Caps) (ls:List Signature):Prop:=
 ∀i j l m:Fin 4,i.val+j.val+l.val+m.val=8 →
 ∀a∈pool i,∀b∈pool j,∀d∈pool l,∀e∈pool m,fit D a b d e → score a b d e∈ls
instance (D ls):Decidable (scan D ls):=by unfold scan;infer_instance
def produced (D:Caps) (L:Signature):Prop:=∃a b d e,law a ∧ law b ∧ law d ∧ law e ∧ fit D a b d e ∧ L=score a b d e
theorem projected {D L ls} (proof:scan D ls) (gen:produced D L):L∈ls:=by
  obtain ⟨a,b,d,e,ha,hb,hd,he,fit,rfl⟩:=gen
  exact proof ⟨a.n,Nat.lt_succ_of_le ha.1⟩ ⟨b.n,Nat.lt_succ_of_le hb.1⟩ ⟨d.n,Nat.lt_succ_of_le hd.1⟩
    ⟨e.n,Nat.lt_succ_of_le he.1⟩ fit.1 _ (ofLaw ha) _ (ofLaw hb) _ (ofLaw hd) _ (ofLaw he) fit
end Cached8101.Cross.BlockBudget.Owners20.Single
