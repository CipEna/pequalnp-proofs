import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Scan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22MeterPrices
namespace Cached8101.Cross.BlockBudget.Front21.P22Meter9X11K6P2Q2T000D6X3X3X4
set_option maxRecDepth 65000
set_option maxHeartbeats 250000000
abbrev l:Params:=⟨9,11,6,2,0,0,0,3,4,1,⟨6,3,3,4⟩⟩
abbrev r:Params:=⟨11,9,6,2,0,0,0,4,3,2,⟨6,3,3,4⟩⟩
def fringeFeeFn (a:Atom):Int:=a.fringeFee
def tagFeeFn (a:Atom):Int:=a.tagFee
namespace Leaf0
abbrev capW:Meter:=⟨3,1⟩
def WScore (a:Atom):Int:=0
theorem sumW (L:Ledger):L.total WScore=0:=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![7,0,0,0,0],![0,2,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![7,0,0,0,0] : Fin 5→Int) a.role - 2*(a.qty 1:Int) - 1*(a.qty 4:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (scanAll (m:=l) (pay:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨3,6⟩
def ZScore (a:Atom):Int:=0
theorem sumZ (L:Ledger):L.total ZScore=0:=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![0,0,0,0,0] : Fin 5→Int) a.role + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (scanAll (m:=r) (pay:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Leaf0
def probe0 (a:Atom):Int:=if a.role=1 ∧ 1≤a.n then 1 else 0
namespace Leaf1
abbrev capW:Meter:=⟨3,6⟩
def WScore (a:Atom):Int:=0
theorem sumW (L:Ledger):L.total WScore=0:=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![0,0,0,0,0] : Fin 5→Int) a.role + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (scanAll (m:=l) (pay:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨3,6⟩
def ZScore (a:Atom):Int:=(2:Int)*probe0 a+((1:Int)*tagFeeFn a+(0))
theorem sumZ (L:Ledger):L.total ZScore=(2:Int)*L.total probe0+((1:Int)*L.total tagFeeFn+(0)):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![6,0,0,0,0],![2,2,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![6,0,0,0,0] : Fin 5→Int) a.role - 2*(a.qty 0:Int) - 2*(a.qty 1:Int) - 1*(a.qty 4:Int) + 1*(a.qty 8:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (scanAll (m:=r) (pay:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Leaf1
namespace Leaf2
abbrev capW:Meter:=⟨3,6⟩
def WScore (a:Atom):Int:=0
theorem sumW (L:Ledger):L.total WScore=0:=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![0,0,0,0,0] : Fin 5→Int) a.role + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (scanAll (m:=l) (pay:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨3,6⟩
def ZScore (a:Atom):Int:=(-86:Int)*probe0 a+(0)
theorem sumZ (L:Ledger):L.total ZScore=(-86:Int)*L.total probe0+(0):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![630,210,0,0,0],![124,28,0,33,14,4,38,10,65,0,0,0,73,17,0,7,3],0⟩
def priceZ (a:Atom):Int:=(![630,210,0,0,0] : Fin 5→Int) a.role - 124*(a.qty 0:Int) - 28*(a.qty 1:Int) - 33*(a.qty 3:Int) - 14*(a.qty 4:Int) - 4*(a.qty 5:Int) - 38*(a.qty 6:Int) - 10*(a.qty 7:Int) + 65*(a.qty 8:Int) + 73*(a.qty 12:Int) + 17*(a.qty 13:Int) - 7*(a.qty 15:Int) + 3*(a.qty 16:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (scanAll (m:=r) (pay:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Leaf2
theorem no {L R u v} (li:Input l L) (ri:Input r R)
    (lr:L.total (fun s=>s.owners)≤R.total (fun s=>s.visibleRoom r))
    (rl:R.total (fun s=>s.owners)≤L.total (fun s=>s.visibleRoom l)) (lf:Fits l u v L) (rf:Fits r v u R):False:=by
  have lc:=rf.caps;have rc:=lf.caps
  change u.dirty≤3 ∧ u.hot≤6 at lc
  change v.dirty≤3 ∧ v.hot≤6 at rc
  have lfr:L.total fringeFeeFn+(v.dirty:Int)≤3:=lf.fringe
  have ltt:L.total tagFeeFn+(v.hot:Int)≤6:=lf.tag
  have rfr:R.total fringeFeeFn+(u.dirty:Int)≤3:=rf.fringe
  have rtt:R.total tagFeeFn+(u.hot:Int)≤6:=rf.tag
  by_cases c0:u.hot≤1
  · have h:=meterCombined li ri Leaf0.W Leaf0.Z (lf.relaxBelow (bound:=Leaf0.capW) (by change u.dirty≤3;omega) (by change u.hot≤1;omega)) (rf.relaxBelow (bound:=Leaf0.capZ) (by change v.dirty≤3;omega) (by change v.hot≤6;omega)) lr rl Leaf0.passW Leaf0.passZ
    rw [Leaf0.sumW,Leaf0.sumZ] at h
    have base:Leaf0.W.limit l+Leaf0.Z.limit r+(0:Int)<0:=by decide +kernel
    omega
  · by_cases c1:R.total probe0≤2
    · have h:=meterCombined li ri Leaf1.W Leaf1.Z (lf.relaxBelow (bound:=Leaf1.capW) (by change u.dirty≤3;omega) (by change u.hot≤6;omega)) (rf.relaxBelow (bound:=Leaf1.capZ) (by change v.dirty≤3;omega) (by change v.hot≤6;omega)) lr rl Leaf1.passW Leaf1.passZ
      rw [Leaf1.sumW,Leaf1.sumZ] at h
      have base:Leaf1.W.limit l+Leaf1.Z.limit r+(8:Int)<0:=by decide +kernel
      omega
    · have h:=meterCombined li ri Leaf2.W Leaf2.Z (lf.relaxBelow (bound:=Leaf2.capW) (by change u.dirty≤3;omega) (by change u.hot≤6;omega)) (rf.relaxBelow (bound:=Leaf2.capZ) (by change v.dirty≤3;omega) (by change v.hot≤6;omega)) lr rl Leaf2.passW Leaf2.passZ
      rw [Leaf2.sumW,Leaf2.sumZ] at h
      have base:Leaf2.W.limit l+Leaf2.Z.limit r+(-258:Int)<0:=by decide +kernel
      omega
end Cached8101.Cross.BlockBudget.Front21.P22Meter9X11K6P2Q2T000D6X3X3X4
#print axioms Cached8101.Cross.BlockBudget.Front21.P22Meter9X11K6P2Q2T000D6X3X3X4.no
