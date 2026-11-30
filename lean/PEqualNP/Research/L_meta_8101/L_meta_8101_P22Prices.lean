import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Ledger
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22VisibleCenters
namespace Cached8101.Cross.BlockBudget.Front21
def Atom.visibleRoom (m:Params) (s:Atom):Nat:=
  if s.extra then 0 else s.v*visibleCap m.b m.r s.t s.g s.b s.v 0
def Weigh.visibleBill (W:Weigh) (against:Nat) (m:Params) (s:Atom):Int:=
  W.cls s.role+(∑i,(W.w i:Int)*feat s i)+(W.cross:Int)*s.owners-(against:Int)*(s.visibleRoom m)
def VisibleCheck (W:Weigh) (against:Nat) (m:Params):Prop:=∀s,Local m s → 0<m.num s.role → 0≤W.visibleBill against m s
theorem visiblePrices {m n L R} (l:Input m L) (r:Input n R) (W Z:Weigh)
    (x:L.total (fun s=>(s.owners:Int))≤R.total (fun s=>(s.visibleRoom n:Int)))
    (y:R.total (fun s=>(s.owners:Int))≤L.total (fun s=>(s.visibleRoom m:Int)))
    (le:VisibleCheck W Z.cross m) (re:VisibleCheck Z W.cross n) (cut:W.limit m+Z.limit n<0):False:=by
  classical
  have side {m L} (inp:Input m L) (C:Weigh) (a:Nat) (chk:VisibleCheck C a m):
      0≤C.limit m+(C.cross:Int)*L.total (fun s=>s.owners)-(a:Int)*L.total (fun s=>s.visibleRoom m):=by
    have good:=inp.localRows
    have low:0≤L.total (C.visibleBill a m):=by
      exact add_nonneg (add_nonneg (Finset.sum_nonneg fun s sm=>chk _ (good.1 s sm).1 (good.1 s sm).2)
        (Finset.sum_nonneg fun s sm=>chk _ (good.2.1 s sm).1 (good.2.1 s sm).2))
        (Finset.sum_nonneg fun s sm=>chk _ (good.2.2 s sm).1 (good.2.2 s sm).2)
    have cl (s:Atom):C.cls s.role=∑j,C.cls j*costClass j s:=by simp [costClass]
    have canon: L.total (C.visibleBill a m)=
        (∑j,C.cls j*L.total (costClass j))+(∑i,(C.w i:Int)*L.total (fun s=>feat s i))+
        (C.cross:Int)*L.total (fun s=>s.owners)-(a:Int)*L.total (fun s=>s.visibleRoom m):=by
      unfold Ledger.total Weigh.visibleBill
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
#print axioms Cached8101.Cross.BlockBudget.Front21.visiblePrices
