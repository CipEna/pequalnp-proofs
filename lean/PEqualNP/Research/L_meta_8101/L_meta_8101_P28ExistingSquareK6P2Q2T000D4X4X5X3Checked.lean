import PEqualNP.Research.L_meta_8101.L_meta_8101_P28ExistingSquareK6P2Q2T000D4X4X5X3CheckPart0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P28ExistingSquareK6P2Q2T000D4X4X5X3CheckPart1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P28ExistingSquareK6P2Q2T000D4X4X5X3CheckPart2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P28ExistingSquareK6P2Q2T000D4X4X5X3CheckPart3
namespace Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X4X5X3
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P28ExistingSquareK6P2Q2T000D4X4X5X3Base
theorem no:discountCase l r:=by
  intro L R u v li ri lr rl lf rf oc pc lpr rpr left right
  have lc:=rf.caps;have rc:=lf.caps
  change u.dirty≤5 ∧ u.hot≤4 at lc
  change v.dirty≤4 ∧ v.hot≤4 at rc
  change L.total mixedUseFn+R.total mixedFringeFn≤0 at oc
  change R.total mixedUseFn+L.total mixedFringeFn≤0 at pc
  have h00:R.total fringeFeeFn+(u.dirty:Int)≤5:=rf.fringe
  have h01:R.total primaryFringeFn+(u.dirty:Int)≤5:=rpr.fringe
  have h10:R.total tagFeeFn+(u.hot:Int)≤4:=rf.tag
  have h11:R.total primaryTagFn+(u.hot:Int)≤4:=rpr.tag
  have h20:L.total fringeFeeFn+(v.dirty:Int)≤4:=lf.fringe
  have h21:L.total primaryFringeFn+(v.dirty:Int)≤4:=lpr.fringe
  have h30:L.total tagFeeFn+(v.hot:Int)≤4:=lf.tag
  have h31:L.total primaryTagFn+(v.hot:Int)≤4:=lpr.tag
  have slope0:L.total fringeDebit2≤11+R.total fringeRefund2:=left.fringe 2
  have slope1:L.total fringeDebit4≤17+R.total fringeRefund4:=left.fringe 4
  have slope2:R.total fringeDebit2≤10+L.total fringeRefund2:=right.fringe 2
  have slope3:R.total fringeDebit4≤16+L.total fringeRefund4:=right.fringe 4
  by_cases h0:u.hot≤1
  · by_cases h1:v.hot≤1
    · by_cases h2:v.dirty≤3
      · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D4X4X5X3L0.W P28ExistingSquareK6P2Q2T000D4X4X5X3L0.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D4X4X5X3L0.capW) (by change u.dirty≤5;omega) (by change u.hot≤1;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D4X4X5X3L0.capZ) (by change v.dirty≤3;omega) (by change v.hot≤1;omega)) lr rl P28ExistingSquareK6P2Q2T000D4X4X5X3L0.passW P28ExistingSquareK6P2Q2T000D4X4X5X3L0.passZ
        rw [P28ExistingSquareK6P2Q2T000D4X4X5X3L0.sumW,P28ExistingSquareK6P2Q2T000D4X4X5X3L0.sumZ] at h
        have base:P28ExistingSquareK6P2Q2T000D4X4X5X3L0.W.limit l+P28ExistingSquareK6P2Q2T000D4X4X5X3L0.Z.limit r+(0:Int)<0:=by decide +kernel
        omega
      · by_cases h3:u.dirty≤3
        · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D4X4X5X3L1.W P28ExistingSquareK6P2Q2T000D4X4X5X3L1.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D4X4X5X3L1.capW) (by change u.dirty≤3;omega) (by change u.hot≤1;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D4X4X5X3L1.capZ) (by change v.dirty≤4;omega) (by change v.hot≤1;omega)) lr rl P28ExistingSquareK6P2Q2T000D4X4X5X3L1.passW P28ExistingSquareK6P2Q2T000D4X4X5X3L1.passZ
          rw [P28ExistingSquareK6P2Q2T000D4X4X5X3L1.sumW,P28ExistingSquareK6P2Q2T000D4X4X5X3L1.sumZ] at h
          have base:P28ExistingSquareK6P2Q2T000D4X4X5X3L1.W.limit l+P28ExistingSquareK6P2Q2T000D4X4X5X3L1.Z.limit r+(2954:Int)<0:=by decide +kernel
          omega
        · by_cases h4:u.hot≤0
          · by_cases h5:R.total probe0≤3
            · by_cases h6:L.total probe1≤0
              · by_cases h7:L.total probe2≤0
                · by_cases h8:L.total probe3≤0
                  · by_cases h9:L.total probe4≤0
                    · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D4X4X5X3L2.W P28ExistingSquareK6P2Q2T000D4X4X5X3L2.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D4X4X5X3L2.capW) (by change u.dirty≤5;omega) (by change u.hot≤0;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D4X4X5X3L2.capZ) (by change v.dirty≤4;omega) (by change v.hot≤1;omega)) lr rl P28ExistingSquareK6P2Q2T000D4X4X5X3L2.passW P28ExistingSquareK6P2Q2T000D4X4X5X3L2.passZ
                      rw [P28ExistingSquareK6P2Q2T000D4X4X5X3L2.sumW,P28ExistingSquareK6P2Q2T000D4X4X5X3L2.sumZ] at h
                      have base:P28ExistingSquareK6P2Q2T000D4X4X5X3L2.W.limit l+P28ExistingSquareK6P2Q2T000D4X4X5X3L2.Z.limit r+(0:Int)<0:=by decide +kernel
                      omega
                    · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D4X4X5X3L3.W P28ExistingSquareK6P2Q2T000D4X4X5X3L3.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D4X4X5X3L3.capW) (by change u.dirty≤5;omega) (by change u.hot≤0;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D4X4X5X3L3.capZ) (by change v.dirty≤4;omega) (by change v.hot≤1;omega)) lr rl P28ExistingSquareK6P2Q2T000D4X4X5X3L3.passW P28ExistingSquareK6P2Q2T000D4X4X5X3L3.passZ
                      rw [P28ExistingSquareK6P2Q2T000D4X4X5X3L3.sumW,P28ExistingSquareK6P2Q2T000D4X4X5X3L3.sumZ] at h
                      have base:P28ExistingSquareK6P2Q2T000D4X4X5X3L3.W.limit l+P28ExistingSquareK6P2Q2T000D4X4X5X3L3.Z.limit r+(1836:Int)<0:=by decide +kernel
                      omega
                  · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D4X4X5X3L4.W P28ExistingSquareK6P2Q2T000D4X4X5X3L4.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D4X4X5X3L4.capW) (by change u.dirty≤5;omega) (by change u.hot≤0;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D4X4X5X3L4.capZ) (by change v.dirty≤4;omega) (by change v.hot≤1;omega)) lr rl P28ExistingSquareK6P2Q2T000D4X4X5X3L4.passW P28ExistingSquareK6P2Q2T000D4X4X5X3L4.passZ
                    rw [P28ExistingSquareK6P2Q2T000D4X4X5X3L4.sumW,P28ExistingSquareK6P2Q2T000D4X4X5X3L4.sumZ] at h
                    have base:P28ExistingSquareK6P2Q2T000D4X4X5X3L4.W.limit l+P28ExistingSquareK6P2Q2T000D4X4X5X3L4.Z.limit r+(-4:Int)<0:=by decide +kernel
                    omega
                · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D4X4X5X3L5.W P28ExistingSquareK6P2Q2T000D4X4X5X3L5.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D4X4X5X3L5.capW) (by change u.dirty≤5;omega) (by change u.hot≤0;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D4X4X5X3L5.capZ) (by change v.dirty≤4;omega) (by change v.hot≤1;omega)) lr rl P28ExistingSquareK6P2Q2T000D4X4X5X3L5.passW P28ExistingSquareK6P2Q2T000D4X4X5X3L5.passZ
                  rw [P28ExistingSquareK6P2Q2T000D4X4X5X3L5.sumW,P28ExistingSquareK6P2Q2T000D4X4X5X3L5.sumZ] at h
                  have base:P28ExistingSquareK6P2Q2T000D4X4X5X3L5.W.limit l+P28ExistingSquareK6P2Q2T000D4X4X5X3L5.Z.limit r+(230972:Int)<0:=by decide +kernel
                  omega
              · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D4X4X5X3L6.W P28ExistingSquareK6P2Q2T000D4X4X5X3L6.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D4X4X5X3L6.capW) (by change u.dirty≤5;omega) (by change u.hot≤0;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D4X4X5X3L6.capZ) (by change v.dirty≤4;omega) (by change v.hot≤1;omega)) lr rl P28ExistingSquareK6P2Q2T000D4X4X5X3L6.passW P28ExistingSquareK6P2Q2T000D4X4X5X3L6.passZ
                rw [P28ExistingSquareK6P2Q2T000D4X4X5X3L6.sumW,P28ExistingSquareK6P2Q2T000D4X4X5X3L6.sumZ] at h
                have base:P28ExistingSquareK6P2Q2T000D4X4X5X3L6.W.limit l+P28ExistingSquareK6P2Q2T000D4X4X5X3L6.Z.limit r+(466:Int)<0:=by decide +kernel
                omega
            · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D4X4X5X3L7.W P28ExistingSquareK6P2Q2T000D4X4X5X3L7.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D4X4X5X3L7.capW) (by change u.dirty≤5;omega) (by change u.hot≤0;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D4X4X5X3L7.capZ) (by change v.dirty≤4;omega) (by change v.hot≤1;omega)) lr rl P28ExistingSquareK6P2Q2T000D4X4X5X3L7.passW P28ExistingSquareK6P2Q2T000D4X4X5X3L7.passZ
              rw [P28ExistingSquareK6P2Q2T000D4X4X5X3L7.sumW,P28ExistingSquareK6P2Q2T000D4X4X5X3L7.sumZ] at h
              have base:P28ExistingSquareK6P2Q2T000D4X4X5X3L7.W.limit l+P28ExistingSquareK6P2Q2T000D4X4X5X3L7.Z.limit r+(-120:Int)<0:=by decide +kernel
              omega
          · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D4X4X5X3L8.W P28ExistingSquareK6P2Q2T000D4X4X5X3L8.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D4X4X5X3L8.capW) (by change u.dirty≤5;omega) (by change u.hot≤1;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D4X4X5X3L8.capZ) (by change v.dirty≤4;omega) (by change v.hot≤1;omega)) lr rl P28ExistingSquareK6P2Q2T000D4X4X5X3L8.passW P28ExistingSquareK6P2Q2T000D4X4X5X3L8.passZ
            rw [P28ExistingSquareK6P2Q2T000D4X4X5X3L8.sumW,P28ExistingSquareK6P2Q2T000D4X4X5X3L8.sumZ] at h
            have base:P28ExistingSquareK6P2Q2T000D4X4X5X3L8.W.limit l+P28ExistingSquareK6P2Q2T000D4X4X5X3L8.Z.limit r+(30:Int)<0:=by decide +kernel
            omega
    · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D4X4X5X3L9.W P28ExistingSquareK6P2Q2T000D4X4X5X3L9.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D4X4X5X3L9.capW) (by change u.dirty≤5;omega) (by change u.hot≤1;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D4X4X5X3L9.capZ) (by change v.dirty≤4;omega) (by change v.hot≤4;omega)) lr rl P28ExistingSquareK6P2Q2T000D4X4X5X3L9.passW P28ExistingSquareK6P2Q2T000D4X4X5X3L9.passZ
      rw [P28ExistingSquareK6P2Q2T000D4X4X5X3L9.sumW,P28ExistingSquareK6P2Q2T000D4X4X5X3L9.sumZ] at h
      have base:P28ExistingSquareK6P2Q2T000D4X4X5X3L9.W.limit l+P28ExistingSquareK6P2Q2T000D4X4X5X3L9.Z.limit r+(8:Int)<0:=by decide +kernel
      omega
  · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D4X4X5X3L10.W P28ExistingSquareK6P2Q2T000D4X4X5X3L10.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D4X4X5X3L10.capW) (by change u.dirty≤5;omega) (by change u.hot≤4;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D4X4X5X3L10.capZ) (by change v.dirty≤4;omega) (by change v.hot≤4;omega)) lr rl P28ExistingSquareK6P2Q2T000D4X4X5X3L10.passW P28ExistingSquareK6P2Q2T000D4X4X5X3L10.passZ
    rw [P28ExistingSquareK6P2Q2T000D4X4X5X3L10.sumW,P28ExistingSquareK6P2Q2T000D4X4X5X3L10.sumZ] at h
    have base:P28ExistingSquareK6P2Q2T000D4X4X5X3L10.W.limit l+P28ExistingSquareK6P2Q2T000D4X4X5X3L10.Z.limit r+(8:Int)<0:=by decide +kernel
    omega
end Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X4X5X3
#print axioms Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X4X5X3.no
