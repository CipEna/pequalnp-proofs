import PEqualNP.Research.L_meta_8101.L_meta_8101_P28ExistingSquareK6P2Q2T000D5X3X4X4CheckPart0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P28ExistingSquareK6P2Q2T000D5X3X4X4CheckPart1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P28ExistingSquareK6P2Q2T000D5X3X4X4CheckPart2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P28ExistingSquareK6P2Q2T000D5X3X4X4CheckPart3
namespace Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D5X3X4X4
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P28ExistingSquareK6P2Q2T000D5X3X4X4Base
theorem no:signedCase l r:=by
  intro L R u v li ri lr rl lf rf oc pc lpr rpr
  have lc:=rf.caps;have rc:=lf.caps
  change u.dirty≤4 ∧ u.hot≤5 at lc
  change v.dirty≤3 ∧ v.hot≤5 at rc
  change L.total mixedUseFn+R.total mixedFringeFn≤0 at oc
  change R.total mixedUseFn+L.total mixedFringeFn≤0 at pc
  have h00:R.total fringeFeeFn+(u.dirty:Int)≤4:=rf.fringe
  have h01:R.total primaryFringeFn+(u.dirty:Int)≤4:=rpr.fringe
  have h10:R.total tagFeeFn+(u.hot:Int)≤5:=rf.tag
  have h11:R.total primaryTagFn+(u.hot:Int)≤5:=rpr.tag
  have h20:L.total fringeFeeFn+(v.dirty:Int)≤3:=lf.fringe
  have h21:L.total primaryFringeFn+(v.dirty:Int)≤3:=lpr.fringe
  have h30:L.total tagFeeFn+(v.hot:Int)≤5:=lf.tag
  have h31:L.total primaryTagFn+(v.hot:Int)≤5:=lpr.tag
  by_cases h0:v.hot≤0
  · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D5X3X4X4L0.W P28ExistingSquareK6P2Q2T000D5X3X4X4L0.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X3X4X4L0.capW) (by change u.dirty≤4;omega) (by change u.hot≤5;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X3X4X4L0.capZ) (by change v.dirty≤3;omega) (by change v.hot≤0;omega)) lr rl P28ExistingSquareK6P2Q2T000D5X3X4X4L0.passW P28ExistingSquareK6P2Q2T000D5X3X4X4L0.passZ
    rw [P28ExistingSquareK6P2Q2T000D5X3X4X4L0.sumW,P28ExistingSquareK6P2Q2T000D5X3X4X4L0.sumZ] at h
    have base:P28ExistingSquareK6P2Q2T000D5X3X4X4L0.W.limit l+P28ExistingSquareK6P2Q2T000D5X3X4X4L0.Z.limit r+(0:Int)<0:=by decide +kernel
    omega
  · by_cases h1:u.hot≤1
    · by_cases h2:v.dirty≤2
      · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D5X3X4X4L1.W P28ExistingSquareK6P2Q2T000D5X3X4X4L1.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X3X4X4L1.capW) (by change u.dirty≤4;omega) (by change u.hot≤1;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X3X4X4L1.capZ) (by change v.dirty≤2;omega) (by change v.hot≤5;omega)) lr rl P28ExistingSquareK6P2Q2T000D5X3X4X4L1.passW P28ExistingSquareK6P2Q2T000D5X3X4X4L1.passZ
        rw [P28ExistingSquareK6P2Q2T000D5X3X4X4L1.sumW,P28ExistingSquareK6P2Q2T000D5X3X4X4L1.sumZ] at h
        have base:P28ExistingSquareK6P2Q2T000D5X3X4X4L1.W.limit l+P28ExistingSquareK6P2Q2T000D5X3X4X4L1.Z.limit r+(0:Int)<0:=by decide +kernel
        omega
      · by_cases h3:v.hot≤1
        · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D5X3X4X4L2.W P28ExistingSquareK6P2Q2T000D5X3X4X4L2.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X3X4X4L2.capW) (by change u.dirty≤4;omega) (by change u.hot≤1;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X3X4X4L2.capZ) (by change v.dirty≤3;omega) (by change v.hot≤1;omega)) lr rl P28ExistingSquareK6P2Q2T000D5X3X4X4L2.passW P28ExistingSquareK6P2Q2T000D5X3X4X4L2.passZ
          rw [P28ExistingSquareK6P2Q2T000D5X3X4X4L2.sumW,P28ExistingSquareK6P2Q2T000D5X3X4X4L2.sumZ] at h
          have base:P28ExistingSquareK6P2Q2T000D5X3X4X4L2.W.limit l+P28ExistingSquareK6P2Q2T000D5X3X4X4L2.Z.limit r+(0:Int)<0:=by decide +kernel
          omega
        · by_cases h4:u.dirty≤2
          · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D5X3X4X4L3.W P28ExistingSquareK6P2Q2T000D5X3X4X4L3.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X3X4X4L3.capW) (by change u.dirty≤2;omega) (by change u.hot≤1;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X3X4X4L3.capZ) (by change v.dirty≤3;omega) (by change v.hot≤5;omega)) lr rl P28ExistingSquareK6P2Q2T000D5X3X4X4L3.passW P28ExistingSquareK6P2Q2T000D5X3X4X4L3.passZ
            rw [P28ExistingSquareK6P2Q2T000D5X3X4X4L3.sumW,P28ExistingSquareK6P2Q2T000D5X3X4X4L3.sumZ] at h
            have base:P28ExistingSquareK6P2Q2T000D5X3X4X4L3.W.limit l+P28ExistingSquareK6P2Q2T000D5X3X4X4L3.Z.limit r+(6:Int)<0:=by decide +kernel
            omega
          · by_cases h5:u.dirty≤3
            · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D5X3X4X4L4.W P28ExistingSquareK6P2Q2T000D5X3X4X4L4.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X3X4X4L4.capW) (by change u.dirty≤3;omega) (by change u.hot≤1;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X3X4X4L4.capZ) (by change v.dirty≤3;omega) (by change v.hot≤5;omega)) lr rl P28ExistingSquareK6P2Q2T000D5X3X4X4L4.passW P28ExistingSquareK6P2Q2T000D5X3X4X4L4.passZ
              rw [P28ExistingSquareK6P2Q2T000D5X3X4X4L4.sumW,P28ExistingSquareK6P2Q2T000D5X3X4X4L4.sumZ] at h
              have base:P28ExistingSquareK6P2Q2T000D5X3X4X4L4.W.limit l+P28ExistingSquareK6P2Q2T000D5X3X4X4L4.Z.limit r+(6:Int)<0:=by decide +kernel
              omega
            · by_cases h6:L.total probe0≤1
              · by_cases h7:L.total probe1≤0
                · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D5X3X4X4L5.W P28ExistingSquareK6P2Q2T000D5X3X4X4L5.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X3X4X4L5.capW) (by change u.dirty≤4;omega) (by change u.hot≤1;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X3X4X4L5.capZ) (by change v.dirty≤3;omega) (by change v.hot≤5;omega)) lr rl P28ExistingSquareK6P2Q2T000D5X3X4X4L5.passW P28ExistingSquareK6P2Q2T000D5X3X4X4L5.passZ
                  rw [P28ExistingSquareK6P2Q2T000D5X3X4X4L5.sumW,P28ExistingSquareK6P2Q2T000D5X3X4X4L5.sumZ] at h
                  have base:P28ExistingSquareK6P2Q2T000D5X3X4X4L5.W.limit l+P28ExistingSquareK6P2Q2T000D5X3X4X4L5.Z.limit r+(26:Int)<0:=by decide +kernel
                  omega
                · by_cases h8:R.total probe2≤1
                  · by_cases h9:L.total probe3≤0
                    · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D5X3X4X4L6.W P28ExistingSquareK6P2Q2T000D5X3X4X4L6.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X3X4X4L6.capW) (by change u.dirty≤4;omega) (by change u.hot≤1;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X3X4X4L6.capZ) (by change v.dirty≤3;omega) (by change v.hot≤5;omega)) lr rl P28ExistingSquareK6P2Q2T000D5X3X4X4L6.passW P28ExistingSquareK6P2Q2T000D5X3X4X4L6.passZ
                      rw [P28ExistingSquareK6P2Q2T000D5X3X4X4L6.sumW,P28ExistingSquareK6P2Q2T000D5X3X4X4L6.sumZ] at h
                      have base:P28ExistingSquareK6P2Q2T000D5X3X4X4L6.W.limit l+P28ExistingSquareK6P2Q2T000D5X3X4X4L6.Z.limit r+(696:Int)<0:=by decide +kernel
                      omega
                    · by_cases h10:L.total probe4≤0
                      · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D5X3X4X4L7.W P28ExistingSquareK6P2Q2T000D5X3X4X4L7.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X3X4X4L7.capW) (by change u.dirty≤4;omega) (by change u.hot≤1;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X3X4X4L7.capZ) (by change v.dirty≤3;omega) (by change v.hot≤5;omega)) lr rl P28ExistingSquareK6P2Q2T000D5X3X4X4L7.passW P28ExistingSquareK6P2Q2T000D5X3X4X4L7.passZ
                        rw [P28ExistingSquareK6P2Q2T000D5X3X4X4L7.sumW,P28ExistingSquareK6P2Q2T000D5X3X4X4L7.sumZ] at h
                        have base:P28ExistingSquareK6P2Q2T000D5X3X4X4L7.W.limit l+P28ExistingSquareK6P2Q2T000D5X3X4X4L7.Z.limit r+(6:Int)<0:=by decide +kernel
                        omega
                      · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D5X3X4X4L8.W P28ExistingSquareK6P2Q2T000D5X3X4X4L8.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X3X4X4L8.capW) (by change u.dirty≤4;omega) (by change u.hot≤1;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X3X4X4L8.capZ) (by change v.dirty≤3;omega) (by change v.hot≤5;omega)) lr rl P28ExistingSquareK6P2Q2T000D5X3X4X4L8.passW P28ExistingSquareK6P2Q2T000D5X3X4X4L8.passZ
                        rw [P28ExistingSquareK6P2Q2T000D5X3X4X4L8.sumW,P28ExistingSquareK6P2Q2T000D5X3X4X4L8.sumZ] at h
                        have base:P28ExistingSquareK6P2Q2T000D5X3X4X4L8.W.limit l+P28ExistingSquareK6P2Q2T000D5X3X4X4L8.Z.limit r+(151:Int)<0:=by decide +kernel
                        omega
                  · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D5X3X4X4L9.W P28ExistingSquareK6P2Q2T000D5X3X4X4L9.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X3X4X4L9.capW) (by change u.dirty≤4;omega) (by change u.hot≤1;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X3X4X4L9.capZ) (by change v.dirty≤3;omega) (by change v.hot≤5;omega)) lr rl P28ExistingSquareK6P2Q2T000D5X3X4X4L9.passW P28ExistingSquareK6P2Q2T000D5X3X4X4L9.passZ
                    rw [P28ExistingSquareK6P2Q2T000D5X3X4X4L9.sumW,P28ExistingSquareK6P2Q2T000D5X3X4X4L9.sumZ] at h
                    have base:P28ExistingSquareK6P2Q2T000D5X3X4X4L9.W.limit l+P28ExistingSquareK6P2Q2T000D5X3X4X4L9.Z.limit r+(-4:Int)<0:=by decide +kernel
                    omega
              · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D5X3X4X4L10.W P28ExistingSquareK6P2Q2T000D5X3X4X4L10.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X3X4X4L10.capW) (by change u.dirty≤4;omega) (by change u.hot≤1;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X3X4X4L10.capZ) (by change v.dirty≤3;omega) (by change v.hot≤5;omega)) lr rl P28ExistingSquareK6P2Q2T000D5X3X4X4L10.passW P28ExistingSquareK6P2Q2T000D5X3X4X4L10.passZ
                rw [P28ExistingSquareK6P2Q2T000D5X3X4X4L10.sumW,P28ExistingSquareK6P2Q2T000D5X3X4X4L10.sumZ] at h
                have base:P28ExistingSquareK6P2Q2T000D5X3X4X4L10.W.limit l+P28ExistingSquareK6P2Q2T000D5X3X4X4L10.Z.limit r+(-21:Int)<0:=by decide +kernel
                omega
    · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D5X3X4X4L11.W P28ExistingSquareK6P2Q2T000D5X3X4X4L11.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X3X4X4L11.capW) (by change u.dirty≤4;omega) (by change u.hot≤5;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D5X3X4X4L11.capZ) (by change v.dirty≤3;omega) (by change v.hot≤5;omega)) lr rl P28ExistingSquareK6P2Q2T000D5X3X4X4L11.passW P28ExistingSquareK6P2Q2T000D5X3X4X4L11.passZ
      rw [P28ExistingSquareK6P2Q2T000D5X3X4X4L11.sumW,P28ExistingSquareK6P2Q2T000D5X3X4X4L11.sumZ] at h
      have base:P28ExistingSquareK6P2Q2T000D5X3X4X4L11.W.limit l+P28ExistingSquareK6P2Q2T000D5X3X4X4L11.Z.limit r+(228:Int)<0:=by decide +kernel
      omega
end Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D5X3X4X4
#print axioms Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D5X3X4X4.no
