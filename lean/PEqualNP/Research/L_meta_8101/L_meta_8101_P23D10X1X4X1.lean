import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X1X4X1L0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X1X4X1L1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X1X4X1L2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X1X4X1L3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X1X4X1L4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X1X4X1L5
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X1X4X1L6
namespace Cached8101.Cross.BlockBudget.Front21.P23D10X1X4X1
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D10X1X4X1Base
theorem no:signedCase l r:=by
  intro L R u v li ri lr rl lf rf oc pc lpr rpr
  have lc:=rf.caps;have rc:=lf.caps
  change u.dirty≤4 ∧ u.hot≤10 at lc
  change v.dirty≤1 ∧ v.hot≤10 at rc
  change L.total mixedUseFn+R.total mixedFringeFn≤1 at oc
  change R.total mixedUseFn+L.total mixedFringeFn≤1 at pc
  have h00:R.total fringeFeeFn+(u.dirty:Int)≤4:=rf.fringe
  have h01:R.total primaryFringeFn+(u.dirty:Int)≤4:=rpr.fringe
  have h10:R.total tagFeeFn+(u.hot:Int)≤10:=rf.tag
  have h11:R.total primaryTagFn+(u.hot:Int)≤10:=rpr.tag
  have h20:L.total fringeFeeFn+(v.dirty:Int)≤1:=lf.fringe
  have h21:L.total primaryFringeFn+(v.dirty:Int)≤1:=lpr.fringe
  have h30:L.total tagFeeFn+(v.hot:Int)≤10:=lf.tag
  have h31:L.total primaryTagFn+(v.hot:Int)≤10:=lpr.tag
  by_cases h0:u.hot≤2
  · by_cases h1:R.total probe0≤0
    · by_cases h2:L.total probe1≤0
      · have h:=meterCombined li ri P23D10X1X4X1L0.W P23D10X1X4X1L0.Z (lf.relaxBelow (bound:=P23D10X1X4X1L0.capW) (by change u.dirty≤4;omega) (by change u.hot≤2;omega)) (rf.relaxBelow (bound:=P23D10X1X4X1L0.capZ) (by change v.dirty≤1;omega) (by change v.hot≤10;omega)) lr rl P23D10X1X4X1L0.passW P23D10X1X4X1L0.passZ
        rw [P23D10X1X4X1L0.sumW,P23D10X1X4X1L0.sumZ] at h
        have base:P23D10X1X4X1L0.W.limit l+P23D10X1X4X1L0.Z.limit r+(0:Int)<0:=by decide +kernel
        omega
      · by_cases h3:L.total probe2≤2
        · by_cases h4:u.dirty≤3
          · by_cases h5:v.hot≤2
            · have h:=meterCombined li ri P23D10X1X4X1L1.W P23D10X1X4X1L1.Z (lf.relaxBelow (bound:=P23D10X1X4X1L1.capW) (by change u.dirty≤3;omega) (by change u.hot≤2;omega)) (rf.relaxBelow (bound:=P23D10X1X4X1L1.capZ) (by change v.dirty≤1;omega) (by change v.hot≤2;omega)) lr rl P23D10X1X4X1L1.passW P23D10X1X4X1L1.passZ
              rw [P23D10X1X4X1L1.sumW,P23D10X1X4X1L1.sumZ] at h
              have base:P23D10X1X4X1L1.W.limit l+P23D10X1X4X1L1.Z.limit r+(6784:Int)<0:=by decide +kernel
              omega
            · have h:=meterCombined li ri P23D10X1X4X1L2.W P23D10X1X4X1L2.Z (lf.relaxBelow (bound:=P23D10X1X4X1L2.capW) (by change u.dirty≤3;omega) (by change u.hot≤2;omega)) (rf.relaxBelow (bound:=P23D10X1X4X1L2.capZ) (by change v.dirty≤1;omega) (by change v.hot≤10;omega)) lr rl P23D10X1X4X1L2.passW P23D10X1X4X1L2.passZ
              rw [P23D10X1X4X1L2.sumW,P23D10X1X4X1L2.sumZ] at h
              have base:P23D10X1X4X1L2.W.limit l+P23D10X1X4X1L2.Z.limit r+(2165420:Int)<0:=by decide +kernel
              omega
          · have h:=meterCombined li ri P23D10X1X4X1L3.W P23D10X1X4X1L3.Z (lf.relaxBelow (bound:=P23D10X1X4X1L3.capW) (by change u.dirty≤4;omega) (by change u.hot≤2;omega)) (rf.relaxBelow (bound:=P23D10X1X4X1L3.capZ) (by change v.dirty≤1;omega) (by change v.hot≤10;omega)) lr rl P23D10X1X4X1L3.passW P23D10X1X4X1L3.passZ
            rw [P23D10X1X4X1L3.sumW,P23D10X1X4X1L3.sumZ] at h
            have base:P23D10X1X4X1L3.W.limit l+P23D10X1X4X1L3.Z.limit r+(5670:Int)<0:=by decide +kernel
            omega
        · have h:=meterCombined li ri P23D10X1X4X1L4.W P23D10X1X4X1L4.Z (lf.relaxBelow (bound:=P23D10X1X4X1L4.capW) (by change u.dirty≤4;omega) (by change u.hot≤2;omega)) (rf.relaxBelow (bound:=P23D10X1X4X1L4.capZ) (by change v.dirty≤1;omega) (by change v.hot≤10;omega)) lr rl P23D10X1X4X1L4.passW P23D10X1X4X1L4.passZ
          rw [P23D10X1X4X1L4.sumW,P23D10X1X4X1L4.sumZ] at h
          have base:P23D10X1X4X1L4.W.limit l+P23D10X1X4X1L4.Z.limit r+(-224:Int)<0:=by decide +kernel
          omega
    · have h:=meterCombined li ri P23D10X1X4X1L5.W P23D10X1X4X1L5.Z (lf.relaxBelow (bound:=P23D10X1X4X1L5.capW) (by change u.dirty≤4;omega) (by change u.hot≤2;omega)) (rf.relaxBelow (bound:=P23D10X1X4X1L5.capZ) (by change v.dirty≤1;omega) (by change v.hot≤10;omega)) lr rl P23D10X1X4X1L5.passW P23D10X1X4X1L5.passZ
      rw [P23D10X1X4X1L5.sumW,P23D10X1X4X1L5.sumZ] at h
      have base:P23D10X1X4X1L5.W.limit l+P23D10X1X4X1L5.Z.limit r+(-78:Int)<0:=by decide +kernel
      omega
  · have h:=meterCombined li ri P23D10X1X4X1L6.W P23D10X1X4X1L6.Z (lf.relaxBelow (bound:=P23D10X1X4X1L6.capW) (by change u.dirty≤4;omega) (by change u.hot≤10;omega)) (rf.relaxBelow (bound:=P23D10X1X4X1L6.capZ) (by change v.dirty≤1;omega) (by change v.hot≤10;omega)) lr rl P23D10X1X4X1L6.passW P23D10X1X4X1L6.passZ
    rw [P23D10X1X4X1L6.sumW,P23D10X1X4X1L6.sumZ] at h
    have base:P23D10X1X4X1L6.W.limit l+P23D10X1X4X1L6.Z.limit r+(182:Int)<0:=by decide +kernel
    omega
end Cached8101.Cross.BlockBudget.Front21.P23D10X1X4X1
#print axioms Cached8101.Cross.BlockBudget.Front21.P23D10X1X4X1.no
