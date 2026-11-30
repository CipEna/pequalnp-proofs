import PEqualNP.Research.L_meta_8101.L_meta_8101_P23MaxQ2T001
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22FastScan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22MeterPrices
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22PhysicalCase
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D10X2X1X3Base
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
abbrev l:Params:=⟨9,11,7,2,0,0,1,3,4,1,⟨10,2,1,3⟩⟩
abbrev r:Params:=⟨11,9,7,2,0,0,1,4,3,2,⟨10,1,2,3⟩⟩
abbrev fringeFeeFn (a:Atom):Int:=a.fringeFee
abbrev tagFeeFn (a:Atom):Int:=a.tagFee
abbrev primaryFringeFn (a:Atom):Int:=a.primaryFringe
abbrev primaryTagFn (a:Atom):Int:=a.primaryTag
abbrev mixedUseFn (a:Atom):Int:=a.mixedUse
abbrev mixedFringeFn (a:Atom):Int:=a.mixedFringe
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D10X2X1X3Base
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D10X2X1X3WinData
open P23SevenQ2T001D10X2X1X3Base Catalogue23
theorem lOk:covers l (select l.D P23MaxQ2T001.lCodes):=
  subCover (m:=l) P23MaxQ2T001.lEq (by decide +kernel) rfl
theorem rOk:covers r (select r.D P23MaxQ2T001.rCodes):=
  subCover (m:=r) P23MaxQ2T001.rEq (by decide +kernel) rfl
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D10X2X1X3WinData
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D10X2X1X3L0
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ2T001D10X2X1X3Base
abbrev capW:Meter:=⟨1,10⟩
def WScore (a:Atom):Int:=(5796:Int)*mixedUseFn a+((152184:Int)*mixedFringeFn a+(0))
theorem sumW (L:Ledger):L.total WScore=(5796:Int)*L.total mixedUseFn+((152184:Int)*L.total mixedFringeFn+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![6222402,0,0,0,2138085],![5682,739044,11364,0,599550,0,305457,0,0,0,251667,0,1798650,0,0,0,0],5682⟩
def priceW (a:Atom):Int:=(![6222402,0,0,0,2138085] : Fin 5→Int) a.role - 5682*(a.n:Int) - 739044*(a.t:Int) - 11364*((if a.pure then a.h else 0):Int) - 599550*((if a.pure then a.g else 0):Int) - 305457*((a.h*a.mt):Int) + 251667*((ce a.t a.g):Int) + 1798650*((if a.extra then a.mt else 0):Int) + 5682*(a.owners:Int) - 56631*(a.visibleRoom l:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 56631 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 56631 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ2T001D10X2X1X3WinData.lOk (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨2,10⟩
def ZScore (a:Atom):Int:=(152184:Int)*mixedUseFn a+((5796:Int)*mixedFringeFn a+(0))
theorem sumZ (L:Ledger):L.total ZScore=(152184:Int)*L.total mixedUseFn+((5796:Int)*L.total mixedFringeFn+(0)):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![1322928,198198,0,0,378708],![244212,76092,0,141994,28644,25364,33624,33624,88482,0,0,0,67248,67248,0,28176,0],56631⟩
def priceZ (a:Atom):Int:=(![1322928,198198,0,0,378708] : Fin 5→Int) a.role - 244212*(a.n:Int) - 76092*(a.t:Int) - 141994*((if a.pure then a.v else 0):Int) - 28644*((if a.pure then a.g else 0):Int) - 25364*((if a.pure then a.b else 0):Int) - 33624*((a.h*a.mt):Int) - 33624*((a.h*a.mf):Int) + 88482*((en a.n a.h):Int) + 67248*((if a.extra then a.mt else 0):Int) + 67248*((if a.extra then a.mf else 0):Int) - 28176*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 56631*(a.owners:Int) - 5682*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 5682 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 5682 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ2T001D10X2X1X3WinData.rOk (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D10X2X1X3L0
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D10X2X1X3
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ2T001D10X2X1X3Base
theorem no:signedCase l r:=by
  intro L R u v li ri lr rl lf rf oc pc lpr rpr
  have lc:=rf.caps;have rc:=lf.caps
  change u.dirty≤1 ∧ u.hot≤10 at lc
  change v.dirty≤2 ∧ v.hot≤10 at rc
  change L.total mixedUseFn+R.total mixedFringeFn≤1 at oc
  change R.total mixedUseFn+L.total mixedFringeFn≤1 at pc
  have h00:R.total fringeFeeFn+(u.dirty:Int)≤1:=rf.fringe
  have h01:R.total primaryFringeFn+(u.dirty:Int)≤1:=rpr.fringe
  have h10:R.total tagFeeFn+(u.hot:Int)≤10:=rf.tag
  have h11:R.total primaryTagFn+(u.hot:Int)≤10:=rpr.tag
  have h20:L.total fringeFeeFn+(v.dirty:Int)≤2:=lf.fringe
  have h21:L.total primaryFringeFn+(v.dirty:Int)≤2:=lpr.fringe
  have h30:L.total tagFeeFn+(v.hot:Int)≤10:=lf.tag
  have h31:L.total primaryTagFn+(v.hot:Int)≤10:=lpr.tag
  have h:=meterCombined li ri P23SevenQ2T001D10X2X1X3L0.W P23SevenQ2T001D10X2X1X3L0.Z (lf.relaxBelow (bound:=P23SevenQ2T001D10X2X1X3L0.capW) (by change u.dirty≤1;omega) (by change u.hot≤10;omega)) (rf.relaxBelow (bound:=P23SevenQ2T001D10X2X1X3L0.capZ) (by change v.dirty≤2;omega) (by change v.hot≤10;omega)) lr rl P23SevenQ2T001D10X2X1X3L0.passW P23SevenQ2T001D10X2X1X3L0.passZ
  rw [P23SevenQ2T001D10X2X1X3L0.sumW,P23SevenQ2T001D10X2X1X3L0.sumZ] at h
  have base:P23SevenQ2T001D10X2X1X3L0.W.limit l+P23SevenQ2T001D10X2X1X3L0.Z.limit r+(157980:Int)<0:=by decide +kernel
  omega
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D10X2X1X3
#print axioms Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D10X2X1X3.no
