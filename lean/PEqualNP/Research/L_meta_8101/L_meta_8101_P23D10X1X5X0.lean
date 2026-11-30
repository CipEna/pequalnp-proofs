import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X1X5X0L0
namespace Cached8101.Cross.BlockBudget.Front21.P23D10X1X5X0
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D10X1X5X0Base
theorem no:signedCase l r:=by
  intro L R u v li ri lr rl lf rf oc pc lpr rpr
  have lc:=rf.caps;have rc:=lf.caps
  change u.dirty≤5 ∧ u.hot≤10 at lc
  change v.dirty≤1 ∧ v.hot≤10 at rc
  change L.total mixedUseFn+R.total mixedFringeFn≤1 at oc
  change R.total mixedUseFn+L.total mixedFringeFn≤1 at pc
  have h00:R.total fringeFeeFn+(u.dirty:Int)≤5:=rf.fringe
  have h01:R.total primaryFringeFn+(u.dirty:Int)≤5:=rpr.fringe
  have h10:R.total tagFeeFn+(u.hot:Int)≤10:=rf.tag
  have h11:R.total primaryTagFn+(u.hot:Int)≤10:=rpr.tag
  have h20:L.total fringeFeeFn+(v.dirty:Int)≤1:=lf.fringe
  have h21:L.total primaryFringeFn+(v.dirty:Int)≤1:=lpr.fringe
  have h30:L.total tagFeeFn+(v.hot:Int)≤10:=lf.tag
  have h31:L.total primaryTagFn+(v.hot:Int)≤10:=lpr.tag
  have h:=meterCombined li ri P23D10X1X5X0L0.W P23D10X1X5X0L0.Z (lf.relaxBelow (bound:=P23D10X1X5X0L0.capW) (by change u.dirty≤5;omega) (by change u.hot≤10;omega)) (rf.relaxBelow (bound:=P23D10X1X5X0L0.capZ) (by change v.dirty≤1;omega) (by change v.hot≤10;omega)) lr rl P23D10X1X5X0L0.passW P23D10X1X5X0L0.passZ
  rw [P23D10X1X5X0L0.sumW,P23D10X1X5X0L0.sumZ] at h
  have base:P23D10X1X5X0L0.W.limit l+P23D10X1X5X0L0.Z.limit r+(1100:Int)<0:=by decide +kernel
  omega
end Cached8101.Cross.BlockBudget.Front21.P23D10X1X5X0
#print axioms Cached8101.Cross.BlockBudget.Front21.P23D10X1X5X0.no
