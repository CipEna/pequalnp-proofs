import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D9X2X5X0L0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D9X2X5X0L1
namespace Cached8101.Cross.BlockBudget.Front21.P23D9X2X5X0
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D9X2X5X0Base
theorem no:signedCase l r:=by
  intro L R u v li ri lr rl lf rf oc pc lpr rpr
  have lc:=rf.caps;have rc:=lf.caps
  change u.dirty≤5 ∧ u.hot≤9 at lc
  change v.dirty≤2 ∧ v.hot≤9 at rc
  change L.total mixedUseFn+R.total mixedFringeFn≤1 at oc
  change R.total mixedUseFn+L.total mixedFringeFn≤1 at pc
  have h00:R.total fringeFeeFn+(u.dirty:Int)≤5:=rf.fringe
  have h01:R.total primaryFringeFn+(u.dirty:Int)≤5:=rpr.fringe
  have h10:R.total tagFeeFn+(u.hot:Int)≤9:=rf.tag
  have h11:R.total primaryTagFn+(u.hot:Int)≤9:=rpr.tag
  have h20:L.total fringeFeeFn+(v.dirty:Int)≤2:=lf.fringe
  have h21:L.total primaryFringeFn+(v.dirty:Int)≤2:=lpr.fringe
  have h30:L.total tagFeeFn+(v.hot:Int)≤9:=lf.tag
  have h31:L.total primaryTagFn+(v.hot:Int)≤9:=lpr.tag
  by_cases h0:v.hot≤1
  · have h:=meterCombined li ri P23D9X2X5X0L0.W P23D9X2X5X0L0.Z (lf.relaxBelow (bound:=P23D9X2X5X0L0.capW) (by change u.dirty≤5;omega) (by change u.hot≤9;omega)) (rf.relaxBelow (bound:=P23D9X2X5X0L0.capZ) (by change v.dirty≤2;omega) (by change v.hot≤1;omega)) lr rl P23D9X2X5X0L0.passW P23D9X2X5X0L0.passZ
    rw [P23D9X2X5X0L0.sumW,P23D9X2X5X0L0.sumZ] at h
    have base:P23D9X2X5X0L0.W.limit l+P23D9X2X5X0L0.Z.limit r+(0:Int)<0:=by decide +kernel
    omega
  · have h:=meterCombined li ri P23D9X2X5X0L1.W P23D9X2X5X0L1.Z (lf.relaxBelow (bound:=P23D9X2X5X0L1.capW) (by change u.dirty≤5;omega) (by change u.hot≤9;omega)) (rf.relaxBelow (bound:=P23D9X2X5X0L1.capZ) (by change v.dirty≤2;omega) (by change v.hot≤9;omega)) lr rl P23D9X2X5X0L1.passW P23D9X2X5X0L1.passZ
    rw [P23D9X2X5X0L1.sumW,P23D9X2X5X0L1.sumZ] at h
    have base:P23D9X2X5X0L1.W.limit l+P23D9X2X5X0L1.Z.limit r+(28:Int)<0:=by decide +kernel
    omega
end Cached8101.Cross.BlockBudget.Front21.P23D9X2X5X0
#print axioms Cached8101.Cross.BlockBudget.Front21.P23D9X2X5X0.no
