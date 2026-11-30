import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D12X1X2X1L0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D12X1X2X1L1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D12X1X2X1L2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D12X1X2X1L3
namespace Cached8101.Cross.BlockBudget.Front21.P23D12X1X2X1
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D12X1X2X1Base
theorem no:signedCase l r:=by
  intro L R u v li ri lr rl lf rf oc pc lpr rpr
  have lc:=rf.caps;have rc:=lf.caps
  change u.dirty≤2 ∧ u.hot≤12 at lc
  change v.dirty≤1 ∧ v.hot≤12 at rc
  change L.total mixedUseFn+R.total mixedFringeFn≤1 at oc
  change R.total mixedUseFn+L.total mixedFringeFn≤1 at pc
  have h00:R.total fringeFeeFn+(u.dirty:Int)≤2:=rf.fringe
  have h01:R.total primaryFringeFn+(u.dirty:Int)≤2:=rpr.fringe
  have h10:R.total tagFeeFn+(u.hot:Int)≤12:=rf.tag
  have h11:R.total primaryTagFn+(u.hot:Int)≤12:=rpr.tag
  have h20:L.total fringeFeeFn+(v.dirty:Int)≤1:=lf.fringe
  have h21:L.total primaryFringeFn+(v.dirty:Int)≤1:=lpr.fringe
  have h30:L.total tagFeeFn+(v.hot:Int)≤12:=lf.tag
  have h31:L.total primaryTagFn+(v.hot:Int)≤12:=lpr.tag
  by_cases h0:u.dirty≤1
  · have h:=meterCombined li ri P23D12X1X2X1L0.W P23D12X1X2X1L0.Z (lf.relaxBelow (bound:=P23D12X1X2X1L0.capW) (by change u.dirty≤1;omega) (by change u.hot≤12;omega)) (rf.relaxBelow (bound:=P23D12X1X2X1L0.capZ) (by change v.dirty≤1;omega) (by change v.hot≤12;omega)) lr rl P23D12X1X2X1L0.passW P23D12X1X2X1L0.passZ
    rw [P23D12X1X2X1L0.sumW,P23D12X1X2X1L0.sumZ] at h
    have base:P23D12X1X2X1L0.W.limit l+P23D12X1X2X1L0.Z.limit r+(0:Int)<0:=by decide +kernel
    omega
  · by_cases h1:R.total probe0≤2
    · have h:=meterCombined li ri P23D12X1X2X1L1.W P23D12X1X2X1L1.Z (lf.relaxBelow (bound:=P23D12X1X2X1L1.capW) (by change u.dirty≤2;omega) (by change u.hot≤12;omega)) (rf.relaxBelow (bound:=P23D12X1X2X1L1.capZ) (by change v.dirty≤1;omega) (by change v.hot≤12;omega)) lr rl P23D12X1X2X1L1.passW P23D12X1X2X1L1.passZ
      rw [P23D12X1X2X1L1.sumW,P23D12X1X2X1L1.sumZ] at h
      have base:P23D12X1X2X1L1.W.limit l+P23D12X1X2X1L1.Z.limit r+(1711102:Int)<0:=by decide +kernel
      omega
    · by_cases h2:R.total probe1≤2
      · have h:=meterCombined li ri P23D12X1X2X1L2.W P23D12X1X2X1L2.Z (lf.relaxBelow (bound:=P23D12X1X2X1L2.capW) (by change u.dirty≤2;omega) (by change u.hot≤12;omega)) (rf.relaxBelow (bound:=P23D12X1X2X1L2.capZ) (by change v.dirty≤1;omega) (by change v.hot≤12;omega)) lr rl P23D12X1X2X1L2.passW P23D12X1X2X1L2.passZ
        rw [P23D12X1X2X1L2.sumW,P23D12X1X2X1L2.sumZ] at h
        have base:P23D12X1X2X1L2.W.limit l+P23D12X1X2X1L2.Z.limit r+(196380:Int)<0:=by decide +kernel
        omega
      · have h:=meterCombined li ri P23D12X1X2X1L3.W P23D12X1X2X1L3.Z (lf.relaxBelow (bound:=P23D12X1X2X1L3.capW) (by change u.dirty≤2;omega) (by change u.hot≤12;omega)) (rf.relaxBelow (bound:=P23D12X1X2X1L3.capZ) (by change v.dirty≤1;omega) (by change v.hot≤12;omega)) lr rl P23D12X1X2X1L3.passW P23D12X1X2X1L3.passZ
        rw [P23D12X1X2X1L3.sumW,P23D12X1X2X1L3.sumZ] at h
        have base:P23D12X1X2X1L3.W.limit l+P23D12X1X2X1L3.Z.limit r+(-230577:Int)<0:=by decide +kernel
        omega
end Cached8101.Cross.BlockBudget.Front21.P23D12X1X2X1
#print axioms Cached8101.Cross.BlockBudget.Front21.P23D12X1X2X1.no
