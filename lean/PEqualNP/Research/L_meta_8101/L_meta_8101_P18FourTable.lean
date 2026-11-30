import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Scheme
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18FourBankData
namespace Cached8101.Cross.BlockBudget.Four18
open SqCert17 (Pr Ba pr ba balanced)
open Scheme18 (makeItem)
def primaryFit (k mode:Nat) (D:Caps) (r s l:Pr):Prop:=
  let n:=r.n+s.n+l.n;let e:=en r.n r.h+en s.n s.h+en l.n l.h
  let pay:=FourBank18.bound (9-k) (k-n) (D.z-e)
  n≤k ∧ k≤r.h+s.h ∧ 9-k≤r.v+s.v ∧ e≤D.z ∧ r.n*r.v+s.n*s.v≤D.x ∧
    k*8+1≤D.z+D.x+r.h*(9-r.h-r.v)+s.h*(9-s.h-s.v)+l.h*min mode (9-l.h)+pay (D.y+D.w) ∧
    k*(k-1)+1≤D.z+r.h*(k-r.h)+s.h*(k-s.h)+l.h*min mode (k-l.h)+pay D.y
instance (k m D r s l):Decidable (primaryFit k m D r s l):=by unfold primaryFit;infer_instance
abbrev Pair:=Item×Item
def testPrim (D:Caps) (P:List Pr) (K:List (Pr×Pr)):Bool:=
  P.all fun r=>P.all fun s=>decide (primaryFit 6 0 D r s ⟨0,0,0⟩ → (r,s)∈K)
def testBack (D:Caps) (B:Nat→Nat→List Ba) (T:List Pair) (q:Pr×Pr):Bool:=
  let (r,s):=q
  (B r.h r.v).all fun a=>(B s.h s.v).all fun b=>decide (balanced 6 D a b ⟨0,0,0⟩ → (makeItem r a,makeItem s b)∈T)
theorem rows {D P K B T}
    (pureOK:∀r:Item,Five17.Valid 6 3 D r → pr r∈P)
    (backOK:∀h:Fin 7,∀v:Fin 4,∀t g:Fin (h.val+1),∀b:Fin (v.val+1),
      clear D 5 5 h v t g b → (⟨t,g,b⟩:Ba)∈B h v)
    (pc:testPrim D P K=true) (bc:K.all (testBack D B T)=true)
    {r s:Item} (rr:Five17.Valid 6 3 D r) (ss:Five17.Valid 6 3 D s)
    (fit:Fits FourBank18.bound 9 6 3 0 D r s zero) (tag:Five17.TagFit FourBank18.bound 6 3 0 D r s zero):
    (r,s)∈T:=by
  obtain ⟨tot,n,h,v,g,b,e,x,z,w,dem⟩:=fit
  have good:primaryFit 6 0 D (pr r) (pr s) ⟨0,0,0⟩:=⟨n,h,v,e,x,dem,tag⟩
  have p:=(List.all_eq_true.mp pc) _ (pureOK r rr)
  have key' := of_decide_eq_true ((List.all_eq_true.mp p) _ (pureOK s ss)) good
  have step:=(List.all_eq_true.mp bc) _ key'
  have hold {i:Item} (live:Five17.Valid 6 3 D i):ba i∈B i.h i.v:=by
    obtain ⟨hk,vu,_,th,gh,bv,_,cl⟩:=live
    exact backOK ⟨i.h,Nat.lt_succ_of_le hk⟩ ⟨i.v,Nat.lt_succ_of_le vu⟩
      ⟨_,Nat.lt_succ_of_le th⟩ ⟨_,Nat.lt_succ_of_le gh⟩ ⟨_,Nat.lt_succ_of_le bv⟩ cl
  have hr:=(List.all_eq_true.mp step) _ (hold rr)
  exact of_decide_eq_true ((List.all_eq_true.mp hr) _ (hold ss)) ⟨tot,g,b,z,w⟩
end Cached8101.Cross.BlockBudget.Four18
