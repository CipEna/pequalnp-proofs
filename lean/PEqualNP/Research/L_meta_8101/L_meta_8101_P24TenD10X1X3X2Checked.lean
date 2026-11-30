import PEqualNP.Research.L_meta_8101.L_meta_8101_P24TenD10X1X3X2CheckPart0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24TenD10X1X3X2CheckPart1
namespace Cached8101.Cross.BlockBudget.Front21.P24TenD10X1X3X2
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24TenD10X1X3X2Base
theorem no:spillCase l r:=by
  intro L R u v li ri lr rl lf rf oc pc lpr rpr left right leftSpill rightSpill
  have lc:=rf.caps;have rc:=lf.caps
  change u.dirty≤3 ∧ u.hot≤10 at lc
  change v.dirty≤1 ∧ v.hot≤10 at rc
  change L.total mixedUseFn+R.total mixedFringeFn≤0 at oc
  change R.total mixedUseFn+L.total mixedFringeFn≤0 at pc
  have h00:R.total fringeFeeFn+(u.dirty:Int)≤3:=rf.fringe
  have h01:R.total primaryFringeFn+(u.dirty:Int)≤3:=rpr.fringe
  have h10:R.total tagFeeFn+(u.hot:Int)≤10:=rf.tag
  have h11:R.total primaryTagFn+(u.hot:Int)≤10:=rpr.tag
  have h20:L.total fringeFeeFn+(v.dirty:Int)≤1:=lf.fringe
  have h21:L.total primaryFringeFn+(v.dirty:Int)≤1:=lpr.fringe
  have h30:L.total tagFeeFn+(v.hot:Int)≤10:=lf.tag
  have h31:L.total primaryTagFn+(v.hot:Int)≤10:=lpr.tag
  have slope0:L.total tagSpillFn≤10:=leftSpill (by decide)
  by_cases h0:u.dirty≤2
  · have h:=meterCombined li ri P24TenD10X1X3X2L0.W P24TenD10X1X3X2L0.Z (lf.relaxBelow (bound:=P24TenD10X1X3X2L0.capW) (by change u.dirty≤2;omega) (by change u.hot≤10;omega)) (rf.relaxBelow (bound:=P24TenD10X1X3X2L0.capZ) (by change v.dirty≤1;omega) (by change v.hot≤10;omega)) lr rl P24TenD10X1X3X2L0.passW P24TenD10X1X3X2L0.passZ
    rw [P24TenD10X1X3X2L0.sumW,P24TenD10X1X3X2L0.sumZ] at h
    have base:P24TenD10X1X3X2L0.W.limit l+P24TenD10X1X3X2L0.Z.limit r+(0:Int)<0:=by decide +kernel
    omega
  · by_cases h1:L.total probe0≤2
    · have h:=meterCombined li ri P24TenD10X1X3X2L1.W P24TenD10X1X3X2L1.Z (lf.relaxBelow (bound:=P24TenD10X1X3X2L1.capW) (by change u.dirty≤3;omega) (by change u.hot≤10;omega)) (rf.relaxBelow (bound:=P24TenD10X1X3X2L1.capZ) (by change v.dirty≤1;omega) (by change v.hot≤10;omega)) lr rl P24TenD10X1X3X2L1.passW P24TenD10X1X3X2L1.passZ
      rw [P24TenD10X1X3X2L1.sumW,P24TenD10X1X3X2L1.sumZ] at h
      have base:P24TenD10X1X3X2L1.W.limit l+P24TenD10X1X3X2L1.Z.limit r+(136:Int)<0:=by decide +kernel
      omega
    · by_cases h2:L.total probe1≤0
      · have h:=meterCombined li ri P24TenD10X1X3X2L2.W P24TenD10X1X3X2L2.Z (lf.relaxBelow (bound:=P24TenD10X1X3X2L2.capW) (by change u.dirty≤3;omega) (by change u.hot≤10;omega)) (rf.relaxBelow (bound:=P24TenD10X1X3X2L2.capZ) (by change v.dirty≤1;omega) (by change v.hot≤10;omega)) lr rl P24TenD10X1X3X2L2.passW P24TenD10X1X3X2L2.passZ
        rw [P24TenD10X1X3X2L2.sumW,P24TenD10X1X3X2L2.sumZ] at h
        have base:P24TenD10X1X3X2L2.W.limit l+P24TenD10X1X3X2L2.Z.limit r+(0:Int)<0:=by decide +kernel
        omega
      · by_cases h3:L.total probe2≤1
        · have h:=meterCombined li ri P24TenD10X1X3X2L3.W P24TenD10X1X3X2L3.Z (lf.relaxBelow (bound:=P24TenD10X1X3X2L3.capW) (by change u.dirty≤3;omega) (by change u.hot≤10;omega)) (rf.relaxBelow (bound:=P24TenD10X1X3X2L3.capZ) (by change v.dirty≤1;omega) (by change v.hot≤10;omega)) lr rl P24TenD10X1X3X2L3.passW P24TenD10X1X3X2L3.passZ
          rw [P24TenD10X1X3X2L3.sumW,P24TenD10X1X3X2L3.sumZ] at h
          have base:P24TenD10X1X3X2L3.W.limit l+P24TenD10X1X3X2L3.Z.limit r+(-42:Int)<0:=by decide +kernel
          omega
        · have h:=meterCombined li ri P24TenD10X1X3X2L4.W P24TenD10X1X3X2L4.Z (lf.relaxBelow (bound:=P24TenD10X1X3X2L4.capW) (by change u.dirty≤3;omega) (by change u.hot≤10;omega)) (rf.relaxBelow (bound:=P24TenD10X1X3X2L4.capZ) (by change v.dirty≤1;omega) (by change v.hot≤10;omega)) lr rl P24TenD10X1X3X2L4.passW P24TenD10X1X3X2L4.passZ
          rw [P24TenD10X1X3X2L4.sumW,P24TenD10X1X3X2L4.sumZ] at h
          have base:P24TenD10X1X3X2L4.W.limit l+P24TenD10X1X3X2L4.Z.limit r+(-24:Int)<0:=by decide +kernel
          omega
end Cached8101.Cross.BlockBudget.Front21.P24TenD10X1X3X2
#print axioms Cached8101.Cross.BlockBudget.Front21.P24TenD10X1X3X2.no
