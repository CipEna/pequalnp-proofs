import PEqualNP.Research.L_meta_8101.L_meta_8101_P17FiveRows
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17SquareBankData
namespace Cached8101.Cross.BlockBudget.SqCert17
structure Pr where
  n:Nat
  h:Nat
  v:Nat
deriving DecidableEq
structure Ba where
  t:Nat
  g:Nat
  b:Nat
deriving DecidableEq
abbrev pr (r:Item):Pr:=⟨r.n,r.h,r.v⟩
abbrev ba (r:Item):Ba:=⟨r.t,r.g,r.b⟩
abbrev Key:=Nat×Nat×Nat×Nat×Nat
def key (r s m:Pr):Key:=(r.h,r.v,s.h,s.v,m.h)
def primaryFit (k mode:Nat) (D:Caps) (r s l:Pr):Prop:=
  let n:=r.n+s.n+l.n;let e:=en r.n r.h+en s.n s.h+en l.n l.h
  let pay:=SquareBank17.bound (9-k) (k-n) (D.z-e)
  n≤k ∧ k≤r.h+s.h ∧ 9-k≤r.v+s.v ∧ e≤D.z ∧ r.n*r.v+s.n*s.v≤D.x ∧
    k*8+1≤D.z+D.x+r.h*(9-r.h-r.v)+s.h*(9-s.h-s.v)+l.h*min mode (9-l.h)+pay (D.y+D.w) ∧
    k*(k-1)+1≤D.z+r.h*(k-r.h)+s.h*(k-s.h)+l.h*min mode (k-l.h)+pay D.y
instance (k m D r s l):Decidable (primaryFit k m D r s l):=by unfold primaryFit;infer_instance
def balanced (k:Nat) (D:Caps) (r s l:Ba):Prop:=r.t+s.t+l.t=k ∧ k≤r.g+s.g+D.y ∧ 9-k≤r.b+s.b+D.w ∧
  ce r.t r.g+ce s.t s.g+ce l.t l.g≤D.z ∧ r.t*r.b+s.t*s.b≤D.x
instance (k D r s l):Decidable (balanced k D r s l):=by unfold balanced;infer_instance
def primCheck (k mode:Nat) (D:Caps) (P M:List Pr) (ks:List Key):Bool:=
  P.all fun r=>P.all fun s=>M.all fun l=>decide (primaryFit k mode D r s l → key r s l∈ks)
def backCheck (k:Nat) (D:Caps) (B:Nat→Nat→List Ba) (q:Key):Bool:=
  let (h,v,j,w,m):=q
  (B h v).all fun r=>(B j w).all fun s=>(B m 0).all fun l=>decide (¬balanced k D r s l)
/-- A finite primary projection and tagged/fringe backup test on the very same three operands. -/
theorem reject {k mode D P M ks B}
    (pureOK:∀r:Item,Five17.Valid k (9-k) D r → pr r∈P)
    (mixOK:∀r:Item,Five17.Valid k 0 D r → (mode=0 → r=zero) → pr r∈M)
    (backOK:∀h:Fin (k+1),∀v:Fin (9-k+1),∀t g:Fin (h.val+1),∀b:Fin (v.val+1),
      clear D 5 5 h v t g b → (⟨t,g,b⟩:Ba)∈B h v)
    (pc:primCheck k mode D P M ks=true) (bc:ks.all (backCheck k D B)=true):
    ¬Five17.SmallProfile SquareBank17.bound 9 k (9-k) 2 mode D:=by
  rintro ⟨r,s,l,rr,ss,_,ll,nil,fit,tag⟩
  obtain ⟨tot,n,h,v,g,b,e,x,z,w,dem⟩:=fit
  have good:primaryFit k mode D (pr r) (pr s) (pr l):=⟨n,h,v,e,x,dem,tag⟩
  have p:=(List.all_eq_true.mp pc) _ (pureOK r rr)
  have q:=(List.all_eq_true.mp p) _ (pureOK s ss)
  have key' := of_decide_eq_true ((List.all_eq_true.mp q) _ (mixOK l ll nil)) good
  have step:=(List.all_eq_true.mp bc) _ key'
  have hold {i:Item} {u} (live:Five17.Valid k u D i) (lim:u≤9-k):ba i∈B i.h i.v:=by
    obtain ⟨hk,vu,_,th,gh,bv,_,cl⟩:=live
    exact backOK ⟨_,Nat.lt_succ_of_le hk⟩ ⟨_,Nat.lt_succ_of_le (vu.trans lim)⟩ ⟨_,Nat.lt_succ_of_le th⟩
      ⟨_,Nat.lt_succ_of_le gh⟩ ⟨_,Nat.lt_succ_of_le bv⟩ cl
  have lr:=hold ll (Nat.zero_le _)
  have lv:l.v=0:=Nat.eq_zero_of_le_zero ll.2.1
  rw [lv] at lr
  have hr:=(List.all_eq_true.mp step) _ (hold rr le_rfl)
  have hs:=(List.all_eq_true.mp hr) _ (hold ss le_rfl)
  exact of_decide_eq_true ((List.all_eq_true.mp hs) _ lr) ⟨tot,g,b,z,w⟩
end Cached8101.Cross.BlockBudget.SqCert17
#print axioms Cached8101.Cross.BlockBudget.SqCert17.reject
