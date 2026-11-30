import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X4X0L0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X4X0L1
namespace Cached8101.Cross.BlockBudget.Front21.P23D11X1X4X0
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D11X1X4X0Base
theorem no:signedCase l r:=by
  intro L R u v li ri lr rl lf rf oc pc lpr rpr
  have lc:=rf.caps;have rc:=lf.caps
  change u.dirty≤4 ∧ u.hot≤11 at lc
  change v.dirty≤1 ∧ v.hot≤11 at rc
  change L.total mixedUseFn+R.total mixedFringeFn≤1 at oc
  change R.total mixedUseFn+L.total mixedFringeFn≤1 at pc
  have h00:R.total fringeFeeFn+(u.dirty:Int)≤4:=rf.fringe
  have h01:R.total primaryFringeFn+(u.dirty:Int)≤4:=rpr.fringe
  have h10:R.total tagFeeFn+(u.hot:Int)≤11:=rf.tag
  have h11:R.total primaryTagFn+(u.hot:Int)≤11:=rpr.tag
  have h20:L.total fringeFeeFn+(v.dirty:Int)≤1:=lf.fringe
  have h21:L.total primaryFringeFn+(v.dirty:Int)≤1:=lpr.fringe
  have h30:L.total tagFeeFn+(v.hot:Int)≤11:=lf.tag
  have h31:L.total primaryTagFn+(v.hot:Int)≤11:=lpr.tag
  by_cases h0:L.total probe0≤0
  · have h:=meterCombined li ri P23D11X1X4X0L0.W P23D11X1X4X0L0.Z (lf.relaxBelow (bound:=P23D11X1X4X0L0.capW) (by change u.dirty≤4;omega) (by change u.hot≤11;omega)) (rf.relaxBelow (bound:=P23D11X1X4X0L0.capZ) (by change v.dirty≤1;omega) (by change v.hot≤11;omega)) lr rl P23D11X1X4X0L0.passW P23D11X1X4X0L0.passZ
    rw [P23D11X1X4X0L0.sumW,P23D11X1X4X0L0.sumZ] at h
    have base:P23D11X1X4X0L0.W.limit l+P23D11X1X4X0L0.Z.limit r+(640:Int)<0:=by decide +kernel
    omega
  · have h:=meterCombined li ri P23D11X1X4X0L1.W P23D11X1X4X0L1.Z (lf.relaxBelow (bound:=P23D11X1X4X0L1.capW) (by change u.dirty≤4;omega) (by change u.hot≤11;omega)) (rf.relaxBelow (bound:=P23D11X1X4X0L1.capZ) (by change v.dirty≤1;omega) (by change v.hot≤11;omega)) lr rl P23D11X1X4X0L1.passW P23D11X1X4X0L1.passZ
    rw [P23D11X1X4X0L1.sumW,P23D11X1X4X0L1.sumZ] at h
    have base:P23D11X1X4X0L1.W.limit l+P23D11X1X4X0L1.Z.limit r+(-1920:Int)<0:=by decide +kernel
    omega
end Cached8101.Cross.BlockBudget.Front21.P23D11X1X4X0
#print axioms Cached8101.Cross.BlockBudget.Front21.P23D11X1X4X0.no
