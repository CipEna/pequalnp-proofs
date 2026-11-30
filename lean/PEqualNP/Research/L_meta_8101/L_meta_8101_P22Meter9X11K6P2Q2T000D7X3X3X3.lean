import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Scan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22MeterPrices
namespace Cached8101.Cross.BlockBudget.Front21.P22Meter9X11K6P2Q2T000D7X3X3X3
set_option maxRecDepth 65000
set_option maxHeartbeats 250000000
abbrev l:Params:=⟨9,11,6,2,0,0,0,3,4,1,⟨7,3,3,3⟩⟩
abbrev r:Params:=⟨11,9,6,2,0,0,0,4,3,2,⟨7,3,3,3⟩⟩
def fringeFeeFn (a:Atom):Int:=a.fringeFee
def tagFeeFn (a:Atom):Int:=a.tagFee
def probe0 (a:Atom):Int:=if a.role=0 ∧ 3≤a.t then 1 else 0
namespace Leaf0
abbrev capW:Meter:=⟨3,7⟩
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
abbrev capZ:Meter:=⟨3,7⟩
def ZScore (a:Atom):Int:=(3:Int)*probe0 a+(0)
theorem sumZ (L:Ledger):L.total ZScore=(3:Int)*L.total probe0+(0):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![5,0,0,0,0],![0,2,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![5,0,0,0,0] : Fin 5→Int) a.role - 2*(a.qty 1:Int) - 1*(a.qty 5:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (scanAll (m:=r) (pay:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Leaf0
namespace Leaf1
abbrev capW:Meter:=⟨3,7⟩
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
abbrev capZ:Meter:=⟨3,7⟩
def ZScore (a:Atom):Int:=(-12:Int)*probe0 a+(0)
theorem sumZ (L:Ledger):L.total ZScore=(-12:Int)*L.total probe0+(0):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![21,0,0,0,0],![0,2,0,0,1,3,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![21,0,0,0,0] : Fin 5→Int) a.role - 2*(a.qty 1:Int) - 1*(a.qty 4:Int) - 3*(a.qty 5:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (scanAll (m:=r) (pay:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Leaf1
theorem no {L R u v} (li:Input l L) (ri:Input r R)
    (lr:L.total (fun s=>s.owners)≤R.total (fun s=>s.visibleRoom r))
    (rl:R.total (fun s=>s.owners)≤L.total (fun s=>s.visibleRoom l)) (lf:Fits l u v L) (rf:Fits r v u R):False:=by
  have lc:=rf.caps;have rc:=lf.caps
  change u.dirty≤3 ∧ u.hot≤7 at lc
  change v.dirty≤3 ∧ v.hot≤7 at rc
  have lfr:L.total fringeFeeFn+(v.dirty:Int)≤3:=lf.fringe
  have ltt:L.total tagFeeFn+(v.hot:Int)≤7:=lf.tag
  have rfr:R.total fringeFeeFn+(u.dirty:Int)≤3:=rf.fringe
  have rtt:R.total tagFeeFn+(u.hot:Int)≤7:=rf.tag
  by_cases c0:R.total probe0≤1
  · have h:=meterCombined li ri Leaf0.W Leaf0.Z (lf.relaxBelow (bound:=Leaf0.capW) (by change u.dirty≤3;omega) (by change u.hot≤7;omega)) (rf.relaxBelow (bound:=Leaf0.capZ) (by change v.dirty≤3;omega) (by change v.hot≤7;omega)) lr rl Leaf0.passW Leaf0.passZ
    rw [Leaf0.sumW,Leaf0.sumZ] at h
    have base:Leaf0.W.limit l+Leaf0.Z.limit r+(3:Int)<0:=by decide +kernel
    omega
  · have h:=meterCombined li ri Leaf1.W Leaf1.Z (lf.relaxBelow (bound:=Leaf1.capW) (by change u.dirty≤3;omega) (by change u.hot≤7;omega)) (rf.relaxBelow (bound:=Leaf1.capZ) (by change v.dirty≤3;omega) (by change v.hot≤7;omega)) lr rl Leaf1.passW Leaf1.passZ
    rw [Leaf1.sumW,Leaf1.sumZ] at h
    have base:Leaf1.W.limit l+Leaf1.Z.limit r+(-24:Int)<0:=by decide +kernel
    omega
end Cached8101.Cross.BlockBudget.Front21.P22Meter9X11K6P2Q2T000D7X3X3X3
#print axioms Cached8101.Cross.BlockBudget.Front21.P22Meter9X11K6P2Q2T000D7X3X3X3.no
