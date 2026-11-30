import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Ledger
namespace Cached8101.Cross.BlockBudget.Front21
theorem separatedPrices {m n L R} (l:Input m L) (r:Input n R) (W Z:Weigh)
    {u v:Int} {leftProbe rightProbe:Atom→Int}
    (x:L.total (fun s=>(s.owners:Int))≤R.total (fun s=>(s.room n:Int)))
    (y:R.total (fun s=>(s.owners:Int))≤L.total (fun s=>(s.room m:Int)))
    (le:∀s,Local m s → 0<m.num s.role → 0≤W.bill Z.cross m s+u*leftProbe s)
    (re:∀s,Local n s → 0<n.num s.role → 0≤Z.bill W.cross n s+v*rightProbe s):
    0≤W.limit m+Z.limit n+u*L.total leftProbe+v*R.total rightProbe:=by
  classical
  have side {m L} (inp:Input m L) (C:Weigh) (a:Nat) (v:Atom→Int) (u:Int) (chk:∀s,Local m s → 0<m.num s.role → 0≤C.bill a m s+u*v s):
      0≤C.limit m+(C.cross:Int)*L.total (fun s=>s.owners)-(a:Int)*L.total (fun s=>s.room m)+u*L.total v:=by
    have good:=inp.localRows
    have low:0≤L.total (fun s=>C.bill a m s+u*v s):=by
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
    have split:L.total (fun s=>C.bill a m s+u*v s)=L.total (C.bill a m)+u*L.total v:=by
      simp only [Ledger.total,Finset.sum_add_distrib,Finset.mul_sum,mul_add];ring
    rw [split,canon] at low
    simp_rw [inp.counts] at low
    have hi:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>mul_le_mul_of_nonneg_left (inp.budgets i) (Int.natCast_nonneg (C.w i)))
    unfold Weigh.limit;omega
  have left:=side l W Z.cross leftProbe u le;have right:=side r Z W.cross rightProbe v re
  have xx:=mul_le_mul_of_nonneg_left x (Int.natCast_nonneg W.cross)
  have yy:=mul_le_mul_of_nonneg_left y (Int.natCast_nonneg Z.cross)
  omega
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.separatedPrices
