import PEqualNP.Research.L_meta_8101.L_meta_8101_P28ExistingSquareK6P2Q2T000D5X5X3X3CheckPart0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P28ExistingSquareK6P2Q2T000D5X5X3X3CheckPart1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P28ExistingSquareK6P2Q2T000D5X5X3X3CheckPart2
namespace Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D5X5X3X3
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P28ExistingSquareK6P2Q2T000D5X5X3X3Base
theorem no:signedCase l r:=by
  intro L R u v li ri lr rl lf rf oc pc lpr rpr
  have lc:=rf.caps;have rc:=lf.caps
  change u.dirty≤3 ∧ u.hot≤5 at lc
  change v.dirty≤5 ∧ v.hot≤5 at rc
  change L.total mixedUseFn+R.total mixedFringeFn≤0 at oc
  change R.total mixedUseFn+L.total mixedFringeFn≤0 at pc
  have h00:R.total fringeFeeFn+(u.dirty:Int)≤3:=rf.fringe
  have h01:R.total primaryFringeFn+(u.dirty:Int)≤3:=rpr.fringe
  have h10:R.total tagFeeFn+(u.hot:Int)≤5:=rf.tag
  have h11:R.total primaryTagFn+(u.hot:Int)≤5:=rpr.tag
  have h20:L.total fringeFeeFn+(v.dirty:Int)≤5:=lf.fringe
  have h21:L.total primaryFringeFn+(v.dirty:Int)≤5:=lpr.fringe
  have h30:L.total tagFeeFn+(v.hot:Int)≤5:=lf.tag
  have h31:L.total primaryTagFn+(v.hot:Int)≤5:=lpr.tag
  by_cases h0:u.hot≤0
  · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D5X5X3X3L0.W P28ExistingSquareK6P2Q2T000D5X5X3X3L0.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X5X3X3L0.capW) (by change u.dirty≤3;omega) (by change u.hot≤0;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X5X3X3L0.capZ) (by change v.dirty≤5;omega) (by change v.hot≤5;omega)) lr rl P28ExistingSquareK6P2Q2T000D5X5X3X3L0.passW P28ExistingSquareK6P2Q2T000D5X5X3X3L0.passZ
    rw [P28ExistingSquareK6P2Q2T000D5X5X3X3L0.sumW,P28ExistingSquareK6P2Q2T000D5X5X3X3L0.sumZ] at h
    have base:P28ExistingSquareK6P2Q2T000D5X5X3X3L0.W.limit l+P28ExistingSquareK6P2Q2T000D5X5X3X3L0.Z.limit r+(0:Int)<0:=by decide +kernel
    omega
  · by_cases h1:u.hot≤1
    · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D5X5X3X3L1.W P28ExistingSquareK6P2Q2T000D5X5X3X3L1.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X5X3X3L1.capW) (by change u.dirty≤3;omega) (by change u.hot≤1;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X5X3X3L1.capZ) (by change v.dirty≤5;omega) (by change v.hot≤5;omega)) lr rl P28ExistingSquareK6P2Q2T000D5X5X3X3L1.passW P28ExistingSquareK6P2Q2T000D5X5X3X3L1.passZ
      rw [P28ExistingSquareK6P2Q2T000D5X5X3X3L1.sumW,P28ExistingSquareK6P2Q2T000D5X5X3X3L1.sumZ] at h
      have base:P28ExistingSquareK6P2Q2T000D5X5X3X3L1.W.limit l+P28ExistingSquareK6P2Q2T000D5X5X3X3L1.Z.limit r+(0:Int)<0:=by decide +kernel
      omega
    · by_cases h2:u.dirty≤2
      · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D5X5X3X3L2.W P28ExistingSquareK6P2Q2T000D5X5X3X3L2.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X5X3X3L2.capW) (by change u.dirty≤2;omega) (by change u.hot≤5;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X5X3X3L2.capZ) (by change v.dirty≤5;omega) (by change v.hot≤5;omega)) lr rl P28ExistingSquareK6P2Q2T000D5X5X3X3L2.passW P28ExistingSquareK6P2Q2T000D5X5X3X3L2.passZ
        rw [P28ExistingSquareK6P2Q2T000D5X5X3X3L2.sumW,P28ExistingSquareK6P2Q2T000D5X5X3X3L2.sumZ] at h
        have base:P28ExistingSquareK6P2Q2T000D5X5X3X3L2.W.limit l+P28ExistingSquareK6P2Q2T000D5X5X3X3L2.Z.limit r+(0:Int)<0:=by decide +kernel
        omega
      · by_cases h3:v.hot≤1
        · by_cases h4:v.dirty≤2
          · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D5X5X3X3L3.W P28ExistingSquareK6P2Q2T000D5X5X3X3L3.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X5X3X3L3.capW) (by change u.dirty≤3;omega) (by change u.hot≤5;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X5X3X3L3.capZ) (by change v.dirty≤2;omega) (by change v.hot≤1;omega)) lr rl P28ExistingSquareK6P2Q2T000D5X5X3X3L3.passW P28ExistingSquareK6P2Q2T000D5X5X3X3L3.passZ
            rw [P28ExistingSquareK6P2Q2T000D5X5X3X3L3.sumW,P28ExistingSquareK6P2Q2T000D5X5X3X3L3.sumZ] at h
            have base:P28ExistingSquareK6P2Q2T000D5X5X3X3L3.W.limit l+P28ExistingSquareK6P2Q2T000D5X5X3X3L3.Z.limit r+(3:Int)<0:=by decide +kernel
            omega
          · by_cases h5:R.total probe0≤0
            · by_cases h6:R.total probe1≤0
              · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D5X5X3X3L4.W P28ExistingSquareK6P2Q2T000D5X5X3X3L4.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X5X3X3L4.capW) (by change u.dirty≤3;omega) (by change u.hot≤5;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X5X3X3L4.capZ) (by change v.dirty≤5;omega) (by change v.hot≤1;omega)) lr rl P28ExistingSquareK6P2Q2T000D5X5X3X3L4.passW P28ExistingSquareK6P2Q2T000D5X5X3X3L4.passZ
                rw [P28ExistingSquareK6P2Q2T000D5X5X3X3L4.sumW,P28ExistingSquareK6P2Q2T000D5X5X3X3L4.sumZ] at h
                have base:P28ExistingSquareK6P2Q2T000D5X5X3X3L4.W.limit l+P28ExistingSquareK6P2Q2T000D5X5X3X3L4.Z.limit r+(3:Int)<0:=by decide +kernel
                omega
              · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D5X5X3X3L5.W P28ExistingSquareK6P2Q2T000D5X5X3X3L5.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X5X3X3L5.capW) (by change u.dirty≤3;omega) (by change u.hot≤5;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X5X3X3L5.capZ) (by change v.dirty≤5;omega) (by change v.hot≤1;omega)) lr rl P28ExistingSquareK6P2Q2T000D5X5X3X3L5.passW P28ExistingSquareK6P2Q2T000D5X5X3X3L5.passZ
                rw [P28ExistingSquareK6P2Q2T000D5X5X3X3L5.sumW,P28ExistingSquareK6P2Q2T000D5X5X3X3L5.sumZ] at h
                have base:P28ExistingSquareK6P2Q2T000D5X5X3X3L5.W.limit l+P28ExistingSquareK6P2Q2T000D5X5X3X3L5.Z.limit r+(8:Int)<0:=by decide +kernel
                omega
            · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D5X5X3X3L6.W P28ExistingSquareK6P2Q2T000D5X5X3X3L6.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X5X3X3L6.capW) (by change u.dirty≤3;omega) (by change u.hot≤5;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X5X3X3L6.capZ) (by change v.dirty≤5;omega) (by change v.hot≤1;omega)) lr rl P28ExistingSquareK6P2Q2T000D5X5X3X3L6.passW P28ExistingSquareK6P2Q2T000D5X5X3X3L6.passZ
              rw [P28ExistingSquareK6P2Q2T000D5X5X3X3L6.sumW,P28ExistingSquareK6P2Q2T000D5X5X3X3L6.sumZ] at h
              have base:P28ExistingSquareK6P2Q2T000D5X5X3X3L6.W.limit l+P28ExistingSquareK6P2Q2T000D5X5X3X3L6.Z.limit r+(392:Int)<0:=by decide +kernel
              omega
        · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D5X5X3X3L7.W P28ExistingSquareK6P2Q2T000D5X5X3X3L7.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X5X3X3L7.capW) (by change u.dirty≤3;omega) (by change u.hot≤5;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X5X3X3L7.capZ) (by change v.dirty≤5;omega) (by change v.hot≤5;omega)) lr rl P28ExistingSquareK6P2Q2T000D5X5X3X3L7.passW P28ExistingSquareK6P2Q2T000D5X5X3X3L7.passZ
          rw [P28ExistingSquareK6P2Q2T000D5X5X3X3L7.sumW,P28ExistingSquareK6P2Q2T000D5X5X3X3L7.sumZ] at h
          have base:P28ExistingSquareK6P2Q2T000D5X5X3X3L7.W.limit l+P28ExistingSquareK6P2Q2T000D5X5X3X3L7.Z.limit r+(1977:Int)<0:=by decide +kernel
          omega
end Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D5X5X3X3
#print axioms Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D5X5X3X3.no
