import PEqualNP.Research.L_meta_8101.L_meta_8101_P22FastScan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22MeterPrices
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22PhysicalCase
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T010D9X1X4X2Base
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
abbrev l:Params:=⟨9,11,7,2,0,1,0,3,4,1,⟨9,1,4,2⟩⟩
abbrev r:Params:=⟨11,9,7,2,1,0,0,4,3,2,⟨9,4,1,2⟩⟩
abbrev fringeFeeFn (a:Atom):Int:=a.fringeFee
abbrev tagFeeFn (a:Atom):Int:=a.tagFee
abbrev primaryFringeFn (a:Atom):Int:=a.primaryFringe
abbrev primaryTagFn (a:Atom):Int:=a.primaryTag
abbrev mixedUseFn (a:Atom):Int:=a.mixedUse
abbrev mixedFringeFn (a:Atom):Int:=a.mixedFringe
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T010D9X1X4X2Base
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T010D9X1X4X2L0
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ2T010D9X1X4X2Base
abbrev capW:Meter:=⟨4,9⟩
def WScore (a:Atom):Int:=0
theorem sumW (L:Ledger):L.total WScore=0:=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![26100,0,0,0,0],![2958,0,0,5220,0,0,1305,1305,1044,0,0,0,1566,1566,0,0,1044],2958⟩
def priceW (a:Atom):Int:=(![26100,0,0,0,0] : Fin 5→Int) a.role - 2958*(a.n:Int) - 5220*((if a.pure then a.v else 0):Int) - 1305*((a.h*a.mt):Int) - 1305*((a.h*a.mf):Int) + 1044*((en a.n a.h):Int) + 1566*((if a.extra then a.mt else 0):Int) + 1566*((if a.extra then a.mf else 0):Int) + 1044*((tailCost a):Int) + 2958*(a.owners:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (scanRowsSound (m:=l) (pay:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,9⟩
def ZScore (a:Atom):Int:=0
theorem sumZ (L:Ledger):L.total ZScore=0:=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![355368,59228,254592,0,0],![55284,75140,0,20400,25296,19890,5100,5100,25670,0,14790,0,10200,10200,0,0,1972],0⟩
def priceZ (a:Atom):Int:=(![355368,59228,254592,0,0] : Fin 5→Int) a.role - 55284*(a.n:Int) - 75140*(a.t:Int) - 20400*((if a.pure then a.v else 0):Int) - 25296*((if a.pure then a.g else 0):Int) - 19890*((if a.pure then a.b else 0):Int) - 5100*((a.h*a.mt):Int) - 5100*((a.h*a.mf):Int) + 25670*((en a.n a.h):Int) + 14790*((ce a.t a.g):Int) + 10200*((if a.extra then a.mt else 0):Int) + 10200*((if a.extra then a.mf else 0):Int) + 1972*((tailCost a):Int) - 2958*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 2958 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 2958 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (scanRowsSound (m:=r) (pay:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T010D9X1X4X2L0
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T010D9X1X4X2
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ2T010D9X1X4X2Base
theorem no:signedCase l r:=by
  intro L R u v li ri lr rl lf rf oc pc lpr rpr
  have lc:=rf.caps;have rc:=lf.caps
  change u.dirty≤4 ∧ u.hot≤9 at lc
  change v.dirty≤1 ∧ v.hot≤9 at rc
  change L.total mixedUseFn+R.total mixedFringeFn≤1 at oc
  change R.total mixedUseFn+L.total mixedFringeFn≤1 at pc
  have h00:R.total fringeFeeFn+(u.dirty:Int)≤4:=rf.fringe
  have h01:R.total primaryFringeFn+(u.dirty:Int)≤4:=rpr.fringe
  have h10:R.total tagFeeFn+(u.hot:Int)≤9:=rf.tag
  have h11:R.total primaryTagFn+(u.hot:Int)≤9:=rpr.tag
  have h20:L.total fringeFeeFn+(v.dirty:Int)≤1:=lf.fringe
  have h21:L.total primaryFringeFn+(v.dirty:Int)≤1:=lpr.fringe
  have h30:L.total tagFeeFn+(v.hot:Int)≤9:=lf.tag
  have h31:L.total primaryTagFn+(v.hot:Int)≤9:=lpr.tag
  have h:=meterCombined li ri P23SevenQ2T010D9X1X4X2L0.W P23SevenQ2T010D9X1X4X2L0.Z (lf.relaxBelow (bound:=P23SevenQ2T010D9X1X4X2L0.capW) (by change u.dirty≤4;omega) (by change u.hot≤9;omega)) (rf.relaxBelow (bound:=P23SevenQ2T010D9X1X4X2L0.capZ) (by change v.dirty≤1;omega) (by change v.hot≤9;omega)) lr rl P23SevenQ2T010D9X1X4X2L0.passW P23SevenQ2T010D9X1X4X2L0.passZ
  rw [P23SevenQ2T010D9X1X4X2L0.sumW,P23SevenQ2T010D9X1X4X2L0.sumZ] at h
  have base:P23SevenQ2T010D9X1X4X2L0.W.limit l+P23SevenQ2T010D9X1X4X2L0.Z.limit r+(0:Int)<0:=by decide +kernel
  omega
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T010D9X1X4X2
#print axioms Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T010D9X1X4X2.no
