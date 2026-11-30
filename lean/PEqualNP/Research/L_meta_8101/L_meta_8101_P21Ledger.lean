import PEqualNP.Research.L_meta_8101.L_meta_8101_P21CollectiveHolders
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TagShore
namespace Cached8101.Cross.BlockBudget.Front21
structure Params where
  a:Nat
  b:Nat
  k:Nat
  p:Nat
  solo:Nat
  idle:Nat
  both:Nat
  d:Nat
  r:Nat
  tail:Nat
  D:Caps
deriving Repr,DecidableEq
structure Atom where
  role:Fin 5
  n:Nat
  h:Nat
  v:Nat
  t:Nat
  g:Nat
  b:Nat
  mt:Nat
  mf:Nat
deriving Repr,DecidableEq
def Params.u (m:Params):=m.a-m.k
def Params.num (m:Params):Fin 5→Nat:=![m.p,m.b-m.k,m.solo,m.idle,m.both]
def Atom.pure (s:Atom):Bool:=s.role==0
def Atom.extra (s:Atom):Bool:=s.role==1
def Atom.owners (s:Atom):Nat:=if s.extra then s.h+s.v else 0
def Atom.room (m:Params) (s:Atom):Nat:=
  if s.extra then 0 else s.v*holderSlots m.b m.r s.t s.g s.v 0
def tailCost (s:Atom):Nat:=s.n*(s.h-1+s.v-2)+(if s.extra then s.mt+s.mf-2 else 0)
def Atom.qty (s:Atom):Fin 17→Nat:=![
  s.n,s.t,if s.pure then s.h else 0,if s.pure then s.v else 0,if s.pure then s.g else 0,
  if s.pure then s.b else 0,s.h*s.mt,s.h*s.mf,en s.n s.h,s.n*s.v,ce s.t s.g,s.t*s.b,
  if s.extra then s.mt else 0,if s.extra then s.mf else 0,
  s.h,if s.extra then 0 else Fringe18.fringePay s.t s.g s.v,tailCost s]
def Params.bound (m:Params):Fin 17→Int:=![
  -(m.k:Int),-(m.k:Int),-(m.k:Int),-(m.u:Int),(m.D.y:Int)-m.k,(m.D.w:Int)-m.u,
  (m.D.z:Int)-(m.k*(m.k-1):Nat),(m.D.x:Int)-(m.k*m.u:Nat),m.D.z,m.D.x,m.D.z,m.D.x,
  m.D.y,m.D.w,3*m.k,-(m.u:Int),m.tail]
def negLaw (i:Fin 17):Bool:=i.val<8 || i.val=15
def feat (s:Atom) (i:Fin 17):Int:=if negLaw i then -(s.qty i:Int) else s.qty i
def Local (m:Params) (s:Atom):Prop:=
  s.h≤m.k ∧ s.v≤m.u ∧ s.n≤3 ∧ s.n≤s.h ∧ primary m.D m.d s.n s.h s.v ∧
  s.t≤s.h ∧ s.g≤s.h ∧ s.b≤s.v ∧
  (if s.extra then s.t=0 ∧ s.g=0 ∧ s.b=0 else clear m.D m.d m.r s.h s.v s.t s.g s.b) ∧
  (s.pure=true → s.n≤s.t ∧ (m.p=1 → s.h=m.k ∧ s.v=m.u)) ∧
  (s.role=3 → s.h=0) ∧ (s.role=4 → 0<s.h) ∧
  s.mt≤m.k-s.h ∧ s.mf≤m.u-s.v ∧
  (if s.pure then s.mt=m.k-s.h ∧ s.mf=m.u-s.v else
   if s.extra then s.mt+s.mf≤m.d ∧ s.mt≤m.D.y ∧ s.mf≤m.D.w else s.mt+s.mf≤(if s.role=4 then 1 else 5))
instance (m s):Decidable (Local m s):=by unfold Local;infer_instance
structure Ledger where
  P:Finset (OperandId 20)
  X:Finset (OperandId 20)
  M:Finset (OperandId 20)
  pu:OperandId 20→Atom
  ex:OperandId 20→Atom
  mi:OperandId 20→Atom
def Ledger.total (L:Ledger) (g:Atom→Int):Int:=(∑s∈L.P,g (L.pu s))+(∑s∈L.X,g (L.ex s))+∑s∈L.M,g (L.mi s)
def Ledger.All (L:Ledger) (g:Atom→Prop):Prop:=(∀s∈L.P,g (L.pu s)) ∧ (∀s∈L.X,g (L.ex s)) ∧ ∀s∈L.M,g (L.mi s)
def costClass (i:Fin 5) (s:Atom):Int:=if s.role=i then 1 else 0
structure Input (m:Params) (L:Ledger):Prop where
  localRows:L.All (fun s=>Local m s ∧ 0<m.num s.role)
  counts:∀i,L.total (costClass i)=m.num i
  budgets:∀i,L.total (fun s=>feat s i)≤m.bound i
structure Weigh where
  cls:Fin 5→Int
  w:Fin 17→Nat
  cross:Nat
def Weigh.bill (W:Weigh) (against:Nat) (m:Params) (s:Atom):Int:=
  W.cls s.role+(∑i,(W.w i:Int)*feat s i)+(W.cross:Int)*s.owners-(against:Int)*(s.room m)
def Weigh.limit (W:Weigh) (m:Params):Int:=(∑i,W.cls i*(m.num i:Int))+∑i,(W.w i:Int)*m.bound i
def Check (W:Weigh) (against:Nat) (m:Params):Prop:=∀s,Local m s → 0<m.num s.role → 0≤W.bill against m s
theorem pairedPrices {m n L R} (l:Input m L) (r:Input n R) (W Z:Weigh)
    (x:L.total (fun s=>(s.owners:Int))≤R.total (fun s=>(s.room n:Int)))
    (y:R.total (fun s=>(s.owners:Int))≤L.total (fun s=>(s.room m:Int)))
    (le:Check W Z.cross m) (re:Check Z W.cross n) (cut:W.limit m+Z.limit n<0):False:=by
  classical
  have side {m L} (inp:Input m L) (C:Weigh) (a:Nat) (chk:Check C a m):
      0≤C.limit m+(C.cross:Int)*L.total (fun s=>s.owners)-(a:Int)*L.total (fun s=>s.room m):=by
    have good:=inp.localRows
    have low:0≤L.total (C.bill a m):=by
      exact add_nonneg (add_nonneg (Finset.sum_nonneg fun s sm=>chk _ (good.1 s sm).1 (good.1 s sm).2)
        (Finset.sum_nonneg fun s sm=>chk _ (good.2.1 s sm).1 (good.2.1 s sm).2))
        (Finset.sum_nonneg fun s sm=>chk _ (good.2.2 s sm).1 (good.2.2 s sm).2)
    have cl (s:Atom):C.cls s.role=∑j,C.cls j*costClass j s:=by simp [costClass]
    have canon: L.total (C.bill a m)=
        (∑j,C.cls j*L.total (costClass j))+(∑i,(C.w i:Int)*L.total (fun s=>feat s i))+
        (C.cross:Int)*L.total (fun s=>s.owners)-(a:Int)*L.total (fun s=>s.room m):=by
      unfold Ledger.total Weigh.bill
      simp_rw [cl]
      simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum,mul_add]
      rw [Finset.sum_comm (s:=L.P) (t:=Finset.univ),Finset.sum_comm (s:=L.X) (t:=Finset.univ),Finset.sum_comm (s:=L.M) (t:=Finset.univ),
        Finset.sum_comm (s:=L.P) (t:=Finset.univ),Finset.sum_comm (s:=L.X) (t:=Finset.univ),Finset.sum_comm (s:=L.M) (t:=Finset.univ)]
      ring
    rw [canon] at low
    simp_rw [inp.counts] at low
    have hi:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>mul_le_mul_of_nonneg_left (inp.budgets i) (Int.natCast_nonneg (C.w i)))
    unfold Weigh.limit;omega
  have left:=side l W Z.cross le;have right:=side r Z W.cross re
  have xx:=mul_le_mul_of_nonneg_left x (Int.natCast_nonneg W.cross)
  have yy:=mul_le_mul_of_nonneg_left y (Int.natCast_nonneg Z.cross)
  omega
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.pairedPrices
