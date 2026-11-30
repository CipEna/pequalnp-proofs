import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D7X2X5X2WinPart0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D7X2X5X2WinPart1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D7X2X5X2WinPart2
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D7X2X5X2
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ3T000D7X2X5X2Base
theorem no:discountCase l r:=by
  intro L R u v li ri lr rl lf rf oc pc lpr rpr left right
  have lc:=rf.caps;have rc:=lf.caps
  change u.dirty≤5 ∧ u.hot≤7 at lc
  change v.dirty≤2 ∧ v.hot≤7 at rc
  change L.total mixedUseFn+R.total mixedFringeFn≤0 at oc
  change R.total mixedUseFn+L.total mixedFringeFn≤0 at pc
  have h00:R.total fringeFeeFn+(u.dirty:Int)≤5:=rf.fringe
  have h01:R.total primaryFringeFn+(u.dirty:Int)≤5:=rpr.fringe
  have h10:R.total tagFeeFn+(u.hot:Int)≤7:=rf.tag
  have h11:R.total primaryTagFn+(u.hot:Int)≤7:=rpr.tag
  have h20:L.total fringeFeeFn+(v.dirty:Int)≤2:=lf.fringe
  have h21:L.total primaryFringeFn+(v.dirty:Int)≤2:=lpr.fringe
  have h30:L.total tagFeeFn+(v.hot:Int)≤7:=lf.tag
  have h31:L.total primaryTagFn+(v.hot:Int)≤7:=lpr.tag
  have slope0:L.total fringeDebit1≤7+R.total fringeRefund1:=left.fringe 1
  have slope1:L.total fringeDebit2≤9+R.total fringeRefund2:=left.fringe 2
  have slope2:L.total fringeDebit4≤13+R.total fringeRefund4:=left.fringe 4
  by_cases h0:u.hot≤1
  · by_cases h1:u.dirty≤4
    · have h:=meterCombined li ri P23SevenQ3T000D7X2X5X2L0.W P23SevenQ3T000D7X2X5X2L0.Z (lf.relaxBelow (bound:=P23SevenQ3T000D7X2X5X2L0.capW) (by change u.dirty≤4;omega) (by change u.hot≤1;omega)) (rf.relaxBelow (bound:=P23SevenQ3T000D7X2X5X2L0.capZ) (by change v.dirty≤2;omega) (by change v.hot≤7;omega)) lr rl P23SevenQ3T000D7X2X5X2L0.passW P23SevenQ3T000D7X2X5X2L0.passZ
      rw [P23SevenQ3T000D7X2X5X2L0.sumW,P23SevenQ3T000D7X2X5X2L0.sumZ] at h
      have base:P23SevenQ3T000D7X2X5X2L0.W.limit l+P23SevenQ3T000D7X2X5X2L0.Z.limit r+(0:Int)<0:=by decide +kernel
      omega
    · by_cases h2:R.total probe0≤1
      · by_cases h3:v.hot≤1
        · by_cases h4:L.total probe1≤0
          · have h:=meterCombined li ri P23SevenQ3T000D7X2X5X2L1.W P23SevenQ3T000D7X2X5X2L1.Z (lf.relaxBelow (bound:=P23SevenQ3T000D7X2X5X2L1.capW) (by change u.dirty≤5;omega) (by change u.hot≤1;omega)) (rf.relaxBelow (bound:=P23SevenQ3T000D7X2X5X2L1.capZ) (by change v.dirty≤2;omega) (by change v.hot≤1;omega)) lr rl P23SevenQ3T000D7X2X5X2L1.passW P23SevenQ3T000D7X2X5X2L1.passZ
            rw [P23SevenQ3T000D7X2X5X2L1.sumW,P23SevenQ3T000D7X2X5X2L1.sumZ] at h
            have base:P23SevenQ3T000D7X2X5X2L1.W.limit l+P23SevenQ3T000D7X2X5X2L1.Z.limit r+(0:Int)<0:=by decide +kernel
            omega
          · by_cases h5:L.total probe2≤0
            · have h:=meterCombined li ri P23SevenQ3T000D7X2X5X2L2.W P23SevenQ3T000D7X2X5X2L2.Z (lf.relaxBelow (bound:=P23SevenQ3T000D7X2X5X2L2.capW) (by change u.dirty≤5;omega) (by change u.hot≤1;omega)) (rf.relaxBelow (bound:=P23SevenQ3T000D7X2X5X2L2.capZ) (by change v.dirty≤2;omega) (by change v.hot≤1;omega)) lr rl P23SevenQ3T000D7X2X5X2L2.passW P23SevenQ3T000D7X2X5X2L2.passZ
              rw [P23SevenQ3T000D7X2X5X2L2.sumW,P23SevenQ3T000D7X2X5X2L2.sumZ] at h
              have base:P23SevenQ3T000D7X2X5X2L2.W.limit l+P23SevenQ3T000D7X2X5X2L2.Z.limit r+(-4:Int)<0:=by decide +kernel
              omega
            · have h:=meterCombined li ri P23SevenQ3T000D7X2X5X2L3.W P23SevenQ3T000D7X2X5X2L3.Z (lf.relaxBelow (bound:=P23SevenQ3T000D7X2X5X2L3.capW) (by change u.dirty≤5;omega) (by change u.hot≤1;omega)) (rf.relaxBelow (bound:=P23SevenQ3T000D7X2X5X2L3.capZ) (by change v.dirty≤2;omega) (by change v.hot≤1;omega)) lr rl P23SevenQ3T000D7X2X5X2L3.passW P23SevenQ3T000D7X2X5X2L3.passZ
              rw [P23SevenQ3T000D7X2X5X2L3.sumW,P23SevenQ3T000D7X2X5X2L3.sumZ] at h
              have base:P23SevenQ3T000D7X2X5X2L3.W.limit l+P23SevenQ3T000D7X2X5X2L3.Z.limit r+(9364:Int)<0:=by decide +kernel
              omega
        · have h:=meterCombined li ri P23SevenQ3T000D7X2X5X2L4.W P23SevenQ3T000D7X2X5X2L4.Z (lf.relaxBelow (bound:=P23SevenQ3T000D7X2X5X2L4.capW) (by change u.dirty≤5;omega) (by change u.hot≤1;omega)) (rf.relaxBelow (bound:=P23SevenQ3T000D7X2X5X2L4.capZ) (by change v.dirty≤2;omega) (by change v.hot≤7;omega)) lr rl P23SevenQ3T000D7X2X5X2L4.passW P23SevenQ3T000D7X2X5X2L4.passZ
          rw [P23SevenQ3T000D7X2X5X2L4.sumW,P23SevenQ3T000D7X2X5X2L4.sumZ] at h
          have base:P23SevenQ3T000D7X2X5X2L4.W.limit l+P23SevenQ3T000D7X2X5X2L4.Z.limit r+(2776:Int)<0:=by decide +kernel
          omega
      · have h:=meterCombined li ri P23SevenQ3T000D7X2X5X2L5.W P23SevenQ3T000D7X2X5X2L5.Z (lf.relaxBelow (bound:=P23SevenQ3T000D7X2X5X2L5.capW) (by change u.dirty≤5;omega) (by change u.hot≤1;omega)) (rf.relaxBelow (bound:=P23SevenQ3T000D7X2X5X2L5.capZ) (by change v.dirty≤2;omega) (by change v.hot≤7;omega)) lr rl P23SevenQ3T000D7X2X5X2L5.passW P23SevenQ3T000D7X2X5X2L5.passZ
        rw [P23SevenQ3T000D7X2X5X2L5.sumW,P23SevenQ3T000D7X2X5X2L5.sumZ] at h
        have base:P23SevenQ3T000D7X2X5X2L5.W.limit l+P23SevenQ3T000D7X2X5X2L5.Z.limit r+(-4:Int)<0:=by decide +kernel
        omega
  · have h:=meterCombined li ri P23SevenQ3T000D7X2X5X2L6.W P23SevenQ3T000D7X2X5X2L6.Z (lf.relaxBelow (bound:=P23SevenQ3T000D7X2X5X2L6.capW) (by change u.dirty≤5;omega) (by change u.hot≤7;omega)) (rf.relaxBelow (bound:=P23SevenQ3T000D7X2X5X2L6.capZ) (by change v.dirty≤2;omega) (by change v.hot≤7;omega)) lr rl P23SevenQ3T000D7X2X5X2L6.passW P23SevenQ3T000D7X2X5X2L6.passZ
    rw [P23SevenQ3T000D7X2X5X2L6.sumW,P23SevenQ3T000D7X2X5X2L6.sumZ] at h
    have base:P23SevenQ3T000D7X2X5X2L6.W.limit l+P23SevenQ3T000D7X2X5X2L6.Z.limit r+(1410:Int)<0:=by decide +kernel
    omega
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D7X2X5X2
#print axioms Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D7X2X5X2.no
