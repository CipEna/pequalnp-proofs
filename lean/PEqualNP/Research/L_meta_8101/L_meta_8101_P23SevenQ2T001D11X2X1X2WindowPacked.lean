import PEqualNP.Research.L_meta_8101.L_meta_8101_P23MaxQ2T001
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22FastScan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22MeterPrices
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22PhysicalCase
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D11X2X1X2Base
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
abbrev l:Params:=⟨9,11,7,2,0,0,1,3,4,1,⟨11,2,1,2⟩⟩
abbrev r:Params:=⟨11,9,7,2,0,0,1,4,3,2,⟨11,1,2,2⟩⟩
abbrev fringeFeeFn (a:Atom):Int:=a.fringeFee
abbrev tagFeeFn (a:Atom):Int:=a.tagFee
abbrev primaryFringeFn (a:Atom):Int:=a.primaryFringe
abbrev primaryTagFn (a:Atom):Int:=a.primaryTag
abbrev mixedUseFn (a:Atom):Int:=a.mixedUse
abbrev mixedFringeFn (a:Atom):Int:=a.mixedFringe
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D11X2X1X2Base
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D11X2X1X2WinData
open P23SevenQ2T001D11X2X1X2Base Catalogue23
theorem lOk:covers l (select l.D P23MaxQ2T001.lCodes):=
  subCover (m:=l) P23MaxQ2T001.lEq (by decide +kernel) rfl
theorem rOk:covers r (select r.D P23MaxQ2T001.rCodes):=
  subCover (m:=r) P23MaxQ2T001.rEq (by decide +kernel) rfl
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D11X2X1X2WinData
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D11X2X1X2L0
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ2T001D11X2X1X2Base
abbrev capW:Meter:=⟨1,11⟩
def WScore (a:Atom):Int:=0
theorem sumW (L:Ledger):L.total WScore=0:=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![453024,0,0,0,153648],![17952,39248,10032,3960,26928,0,23936,0,5984,0,13464,0,35904,0,0,1892,0],17952⟩
def priceW (a:Atom):Int:=(![453024,0,0,0,153648] : Fin 5→Int) a.role - 17952*(a.n:Int) - 39248*(a.t:Int) - 10032*((if a.pure then a.h else 0):Int) - 3960*((if a.pure then a.v else 0):Int) - 26928*((if a.pure then a.g else 0):Int) - 23936*((a.h*a.mt):Int) + 5984*((en a.n a.h):Int) + 13464*((ce a.t a.g):Int) + 35904*((if a.extra then a.mt else 0):Int) - 1892*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 17952*(a.owners:Int) - 3124*(a.visibleRoom l:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 3124 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 3124 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ2T001D11X2X1X2WinData.lOk (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨2,11⟩
def ZScore (a:Atom):Int:=0
theorem sumZ (L:Ledger):L.total ZScore=0:=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![3132336,989842,0,0,1505550],![748970,148152,0,532890,0,32352,55632,106578,250925,0,0,0,111264,246439,0,32994,0],3124⟩
def priceZ (a:Atom):Int:=(![3132336,989842,0,0,1505550] : Fin 5→Int) a.role - 748970*(a.n:Int) - 148152*(a.t:Int) - 532890*((if a.pure then a.v else 0):Int) - 32352*((if a.pure then a.b else 0):Int) - 55632*((a.h*a.mt):Int) - 106578*((a.h*a.mf):Int) + 250925*((en a.n a.h):Int) + 111264*((if a.extra then a.mt else 0):Int) + 246439*((if a.extra then a.mf else 0):Int) - 32994*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 3124*(a.owners:Int) - 17952*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 17952 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 17952 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ2T001D11X2X1X2WinData.rOk (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D11X2X1X2L0
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D11X2X1X2
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ2T001D11X2X1X2Base
theorem no:signedCase l r:=by
  intro L R u v li ri lr rl lf rf oc pc lpr rpr
  have lc:=rf.caps;have rc:=lf.caps
  change u.dirty≤1 ∧ u.hot≤11 at lc
  change v.dirty≤2 ∧ v.hot≤11 at rc
  change L.total mixedUseFn+R.total mixedFringeFn≤1 at oc
  change R.total mixedUseFn+L.total mixedFringeFn≤1 at pc
  have h00:R.total fringeFeeFn+(u.dirty:Int)≤1:=rf.fringe
  have h01:R.total primaryFringeFn+(u.dirty:Int)≤1:=rpr.fringe
  have h10:R.total tagFeeFn+(u.hot:Int)≤11:=rf.tag
  have h11:R.total primaryTagFn+(u.hot:Int)≤11:=rpr.tag
  have h20:L.total fringeFeeFn+(v.dirty:Int)≤2:=lf.fringe
  have h21:L.total primaryFringeFn+(v.dirty:Int)≤2:=lpr.fringe
  have h30:L.total tagFeeFn+(v.hot:Int)≤11:=lf.tag
  have h31:L.total primaryTagFn+(v.hot:Int)≤11:=lpr.tag
  have h:=meterCombined li ri P23SevenQ2T001D11X2X1X2L0.W P23SevenQ2T001D11X2X1X2L0.Z (lf.relaxBelow (bound:=P23SevenQ2T001D11X2X1X2L0.capW) (by change u.dirty≤1;omega) (by change u.hot≤11;omega)) (rf.relaxBelow (bound:=P23SevenQ2T001D11X2X1X2L0.capZ) (by change v.dirty≤2;omega) (by change v.hot≤11;omega)) lr rl P23SevenQ2T001D11X2X1X2L0.passW P23SevenQ2T001D11X2X1X2L0.passZ
  rw [P23SevenQ2T001D11X2X1X2L0.sumW,P23SevenQ2T001D11X2X1X2L0.sumZ] at h
  have base:P23SevenQ2T001D11X2X1X2L0.W.limit l+P23SevenQ2T001D11X2X1X2L0.Z.limit r+(0:Int)<0:=by decide +kernel
  omega
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D11X2X1X2
#print axioms Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D11X2X1X2.no
