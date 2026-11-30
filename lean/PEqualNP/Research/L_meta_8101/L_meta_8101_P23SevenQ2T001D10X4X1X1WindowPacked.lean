import PEqualNP.Research.L_meta_8101.L_meta_8101_P23MaxQ2T001
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22FastScan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22MeterPrices
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22PhysicalCase
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D10X4X1X1Base
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
abbrev l:Params:=⟨9,11,7,2,0,0,1,3,4,1,⟨10,4,1,1⟩⟩
abbrev r:Params:=⟨11,9,7,2,0,0,1,4,3,2,⟨10,1,4,1⟩⟩
abbrev fringeFeeFn (a:Atom):Int:=a.fringeFee
abbrev tagFeeFn (a:Atom):Int:=a.tagFee
abbrev primaryFringeFn (a:Atom):Int:=a.primaryFringe
abbrev primaryTagFn (a:Atom):Int:=a.primaryTag
abbrev mixedUseFn (a:Atom):Int:=a.mixedUse
abbrev mixedFringeFn (a:Atom):Int:=a.mixedFringe
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D10X4X1X1Base
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D10X4X1X1WinData
open P23SevenQ2T001D10X4X1X1Base Catalogue23
theorem lOk:covers l (select l.D P23MaxQ2T001.lCodes):=
  subCover (m:=l) P23MaxQ2T001.lEq (by decide +kernel) rfl
theorem rOk:covers r (select r.D P23MaxQ2T001.rCodes):=
  subCover (m:=r) P23MaxQ2T001.rEq (by decide +kernel) rfl
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D10X4X1X1WinData
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D10X4X1X1L0
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ2T001D10X4X1X1Base
abbrev capW:Meter:=⟨1,10⟩
def WScore (a:Atom):Int:=0
theorem sumW (L:Ledger):L.total WScore=0:=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![2112,0,0,0,754],![78,220,42,36,148,0,104,0,26,0,74,0,156,0,0,0,0],78⟩
def priceW (a:Atom):Int:=(![2112,0,0,0,754] : Fin 5→Int) a.role - 78*(a.n:Int) - 220*(a.t:Int) - 42*((if a.pure then a.h else 0):Int) - 36*((if a.pure then a.v else 0):Int) - 148*((if a.pure then a.g else 0):Int) - 104*((a.h*a.mt):Int) + 26*((en a.n a.h):Int) + 74*((ce a.t a.g):Int) + 156*((if a.extra then a.mt else 0):Int) + 78*(a.owners:Int) - 16*(a.visibleRoom l:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 16 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 16 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ2T001D10X4X1X1WinData.lOk (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨4,10⟩
def ZScore (a:Atom):Int:=0
theorem sumZ (L:Ledger):L.total ZScore=0:=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![10248,2098,0,0,3558],![1658,392,0,1376,0,436,224,322,593,0,0,0,448,644,0,0,132],16⟩
def priceZ (a:Atom):Int:=(![10248,2098,0,0,3558] : Fin 5→Int) a.role - 1658*(a.n:Int) - 392*(a.t:Int) - 1376*((if a.pure then a.v else 0):Int) - 436*((if a.pure then a.b else 0):Int) - 224*((a.h*a.mt):Int) - 322*((a.h*a.mf):Int) + 593*((en a.n a.h):Int) + 448*((if a.extra then a.mt else 0):Int) + 644*((if a.extra then a.mf else 0):Int) + 132*((tailCost a):Int) + 16*(a.owners:Int) - 78*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 78 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 78 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ2T001D10X4X1X1WinData.rOk (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D10X4X1X1L0
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D10X4X1X1
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ2T001D10X4X1X1Base
theorem no:signedCase l r:=by
  intro L R u v li ri lr rl lf rf oc pc lpr rpr
  have lc:=rf.caps;have rc:=lf.caps
  change u.dirty≤1 ∧ u.hot≤10 at lc
  change v.dirty≤4 ∧ v.hot≤10 at rc
  change L.total mixedUseFn+R.total mixedFringeFn≤1 at oc
  change R.total mixedUseFn+L.total mixedFringeFn≤1 at pc
  have h00:R.total fringeFeeFn+(u.dirty:Int)≤1:=rf.fringe
  have h01:R.total primaryFringeFn+(u.dirty:Int)≤1:=rpr.fringe
  have h10:R.total tagFeeFn+(u.hot:Int)≤10:=rf.tag
  have h11:R.total primaryTagFn+(u.hot:Int)≤10:=rpr.tag
  have h20:L.total fringeFeeFn+(v.dirty:Int)≤4:=lf.fringe
  have h21:L.total primaryFringeFn+(v.dirty:Int)≤4:=lpr.fringe
  have h30:L.total tagFeeFn+(v.hot:Int)≤10:=lf.tag
  have h31:L.total primaryTagFn+(v.hot:Int)≤10:=lpr.tag
  have h:=meterCombined li ri P23SevenQ2T001D10X4X1X1L0.W P23SevenQ2T001D10X4X1X1L0.Z (lf.relaxBelow (bound:=P23SevenQ2T001D10X4X1X1L0.capW) (by change u.dirty≤1;omega) (by change u.hot≤10;omega)) (rf.relaxBelow (bound:=P23SevenQ2T001D10X4X1X1L0.capZ) (by change v.dirty≤4;omega) (by change v.hot≤10;omega)) lr rl P23SevenQ2T001D10X4X1X1L0.passW P23SevenQ2T001D10X4X1X1L0.passZ
  rw [P23SevenQ2T001D10X4X1X1L0.sumW,P23SevenQ2T001D10X4X1X1L0.sumZ] at h
  have base:P23SevenQ2T001D10X4X1X1L0.W.limit l+P23SevenQ2T001D10X4X1X1L0.Z.limit r+(0:Int)<0:=by decide +kernel
  omega
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D10X4X1X1
#print axioms Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D10X4X1X1.no
