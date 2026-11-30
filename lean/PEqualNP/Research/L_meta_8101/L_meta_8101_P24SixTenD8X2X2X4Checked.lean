import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD8X2X2X4CheckPart0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD8X2X2X4CheckPart1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD8X2X2X4CheckPart2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD8X2X2X4CheckPart3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD8X2X2X4CheckPart4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD8X2X2X4CheckPart5
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD8X2X2X4
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24SixTenD8X2X2X4Base
theorem no:thresholdCase l r:=by
  intro L R u v li ri lr rl lf rf oc pc lpr rpr left right leftSpill rightSpill leftAt rightAt
  have lc:=rf.caps;have rc:=lf.caps
  change u.dirty≤2 ∧ u.hot≤8 at lc
  change v.dirty≤2 ∧ v.hot≤8 at rc
  change L.total mixedUseFn+R.total mixedFringeFn≤0 at oc
  change R.total mixedUseFn+L.total mixedFringeFn≤0 at pc
  have h00:R.total fringeFeeFn+(u.dirty:Int)≤2:=rf.fringe
  have h01:R.total primaryFringeFn+(u.dirty:Int)≤2:=rpr.fringe
  have h10:R.total tagFeeFn+(u.hot:Int)≤8:=rf.tag
  have h11:R.total primaryTagFn+(u.hot:Int)≤8:=rpr.tag
  have h20:L.total fringeFeeFn+(v.dirty:Int)≤2:=lf.fringe
  have h21:L.total primaryFringeFn+(v.dirty:Int)≤2:=lpr.fringe
  have h30:L.total tagFeeFn+(v.hot:Int)≤8:=lf.tag
  have h31:L.total primaryTagFn+(v.hot:Int)≤8:=lpr.tag
  have slope0:L.total fringeDebit2≤10+R.total fringeRefund2:=left.fringe 2
  have slope1:L.total threshold3≤8:=leftAt 3 (by decide)
  have slope2:L.total fringeDebit4≤18+R.total fringeRefund4:=left.fringe 4
  have slope3:R.total threshold2≤8:=rightAt 2 (by decide)
  have slope4:R.total threshold3≤8:=rightAt 3 (by decide)
  have slope5:R.total fringeDebit4≤18+L.total fringeRefund4:=right.fringe 4
  by_cases h0:R.total probe0≤1
  · by_cases h1:R.total probe1≤2
    · have h:=meterCombined li ri P24SixTenD8X2X2X4L0.W P24SixTenD8X2X2X4L0.Z (lf.relaxBelow (bound:=P24SixTenD8X2X2X4L0.capW) (by change u.dirty≤2;omega) (by change u.hot≤8;omega)) (rf.relaxBelow (bound:=P24SixTenD8X2X2X4L0.capZ) (by change v.dirty≤2;omega) (by change v.hot≤8;omega)) lr rl P24SixTenD8X2X2X4L0.passW P24SixTenD8X2X2X4L0.passZ
      rw [P24SixTenD8X2X2X4L0.sumW,P24SixTenD8X2X2X4L0.sumZ] at h
      have base:P24SixTenD8X2X2X4L0.W.limit l+P24SixTenD8X2X2X4L0.Z.limit r+(30:Int)<0:=by decide +kernel
      omega
    · by_cases h2:L.total probe2≤0
      · by_cases h3:L.total probe3≤1
        · by_cases h4:R.total probe4≤0
          · by_cases h5:v.dirty≤1
            · have h:=meterCombined li ri P24SixTenD8X2X2X4L1.W P24SixTenD8X2X2X4L1.Z (lf.relaxBelow (bound:=P24SixTenD8X2X2X4L1.capW) (by change u.dirty≤2;omega) (by change u.hot≤8;omega)) (rf.relaxBelow (bound:=P24SixTenD8X2X2X4L1.capZ) (by change v.dirty≤1;omega) (by change v.hot≤8;omega)) lr rl P24SixTenD8X2X2X4L1.passW P24SixTenD8X2X2X4L1.passZ
              rw [P24SixTenD8X2X2X4L1.sumW,P24SixTenD8X2X2X4L1.sumZ] at h
              have base:P24SixTenD8X2X2X4L1.W.limit l+P24SixTenD8X2X2X4L1.Z.limit r+(156:Int)<0:=by decide +kernel
              omega
            · by_cases h6:v.hot≤2
              · have h:=meterCombined li ri P24SixTenD8X2X2X4L2.W P24SixTenD8X2X2X4L2.Z (lf.relaxBelow (bound:=P24SixTenD8X2X2X4L2.capW) (by change u.dirty≤2;omega) (by change u.hot≤8;omega)) (rf.relaxBelow (bound:=P24SixTenD8X2X2X4L2.capZ) (by change v.dirty≤2;omega) (by change v.hot≤2;omega)) lr rl P24SixTenD8X2X2X4L2.passW P24SixTenD8X2X2X4L2.passZ
                rw [P24SixTenD8X2X2X4L2.sumW,P24SixTenD8X2X2X4L2.sumZ] at h
                have base:P24SixTenD8X2X2X4L2.W.limit l+P24SixTenD8X2X2X4L2.Z.limit r+(56:Int)<0:=by decide +kernel
                omega
              · by_cases h7:u.dirty≤1
                · have h:=meterCombined li ri P24SixTenD8X2X2X4L3.W P24SixTenD8X2X2X4L3.Z (lf.relaxBelow (bound:=P24SixTenD8X2X2X4L3.capW) (by change u.dirty≤1;omega) (by change u.hot≤8;omega)) (rf.relaxBelow (bound:=P24SixTenD8X2X2X4L3.capZ) (by change v.dirty≤2;omega) (by change v.hot≤8;omega)) lr rl P24SixTenD8X2X2X4L3.passW P24SixTenD8X2X2X4L3.passZ
                  rw [P24SixTenD8X2X2X4L3.sumW,P24SixTenD8X2X2X4L3.sumZ] at h
                  have base:P24SixTenD8X2X2X4L3.W.limit l+P24SixTenD8X2X2X4L3.Z.limit r+(5:Int)<0:=by decide +kernel
                  omega
                · by_cases h8:R.total probe5≤0
                  · by_cases h9:R.total probe6≤0
                    · by_cases h10:u.hot≤2
                      · have h:=meterCombined li ri P24SixTenD8X2X2X4L4.W P24SixTenD8X2X2X4L4.Z (lf.relaxBelow (bound:=P24SixTenD8X2X2X4L4.capW) (by change u.dirty≤2;omega) (by change u.hot≤2;omega)) (rf.relaxBelow (bound:=P24SixTenD8X2X2X4L4.capZ) (by change v.dirty≤2;omega) (by change v.hot≤8;omega)) lr rl P24SixTenD8X2X2X4L4.passW P24SixTenD8X2X2X4L4.passZ
                        rw [P24SixTenD8X2X2X4L4.sumW,P24SixTenD8X2X2X4L4.sumZ] at h
                        have base:P24SixTenD8X2X2X4L4.W.limit l+P24SixTenD8X2X2X4L4.Z.limit r+(10:Int)<0:=by decide +kernel
                        omega
                      · have h:=meterCombined li ri P24SixTenD8X2X2X4L5.W P24SixTenD8X2X2X4L5.Z (lf.relaxBelow (bound:=P24SixTenD8X2X2X4L5.capW) (by change u.dirty≤2;omega) (by change u.hot≤8;omega)) (rf.relaxBelow (bound:=P24SixTenD8X2X2X4L5.capZ) (by change v.dirty≤2;omega) (by change v.hot≤8;omega)) lr rl P24SixTenD8X2X2X4L5.passW P24SixTenD8X2X2X4L5.passZ
                        rw [P24SixTenD8X2X2X4L5.sumW,P24SixTenD8X2X2X4L5.sumZ] at h
                        have base:P24SixTenD8X2X2X4L5.W.limit l+P24SixTenD8X2X2X4L5.Z.limit r+(208:Int)<0:=by decide +kernel
                        omega
                    · by_cases h10:R.total probe7≤0
                      · have h:=meterCombined li ri P24SixTenD8X2X2X4L6.W P24SixTenD8X2X2X4L6.Z (lf.relaxBelow (bound:=P24SixTenD8X2X2X4L6.capW) (by change u.dirty≤2;omega) (by change u.hot≤8;omega)) (rf.relaxBelow (bound:=P24SixTenD8X2X2X4L6.capZ) (by change v.dirty≤2;omega) (by change v.hot≤8;omega)) lr rl P24SixTenD8X2X2X4L6.passW P24SixTenD8X2X2X4L6.passZ
                        rw [P24SixTenD8X2X2X4L6.sumW,P24SixTenD8X2X2X4L6.sumZ] at h
                        have base:P24SixTenD8X2X2X4L6.W.limit l+P24SixTenD8X2X2X4L6.Z.limit r+(24:Int)<0:=by decide +kernel
                        omega
                      · by_cases h11:R.total probe8≤0
                        · by_cases h12:R.total probe9≤0
                          · have h:=meterCombined li ri P24SixTenD8X2X2X4L7.W P24SixTenD8X2X2X4L7.Z (lf.relaxBelow (bound:=P24SixTenD8X2X2X4L7.capW) (by change u.dirty≤2;omega) (by change u.hot≤8;omega)) (rf.relaxBelow (bound:=P24SixTenD8X2X2X4L7.capZ) (by change v.dirty≤2;omega) (by change v.hot≤8;omega)) lr rl P24SixTenD8X2X2X4L7.passW P24SixTenD8X2X2X4L7.passZ
                            rw [P24SixTenD8X2X2X4L7.sumW,P24SixTenD8X2X2X4L7.sumZ] at h
                            have base:P24SixTenD8X2X2X4L7.W.limit l+P24SixTenD8X2X2X4L7.Z.limit r+(0:Int)<0:=by decide +kernel
                            omega
                          · by_cases h13:u.hot≤2
                            · have h:=meterCombined li ri P24SixTenD8X2X2X4L8.W P24SixTenD8X2X2X4L8.Z (lf.relaxBelow (bound:=P24SixTenD8X2X2X4L8.capW) (by change u.dirty≤2;omega) (by change u.hot≤2;omega)) (rf.relaxBelow (bound:=P24SixTenD8X2X2X4L8.capZ) (by change v.dirty≤2;omega) (by change v.hot≤8;omega)) lr rl P24SixTenD8X2X2X4L8.passW P24SixTenD8X2X2X4L8.passZ
                              rw [P24SixTenD8X2X2X4L8.sumW,P24SixTenD8X2X2X4L8.sumZ] at h
                              have base:P24SixTenD8X2X2X4L8.W.limit l+P24SixTenD8X2X2X4L8.Z.limit r+(10:Int)<0:=by decide +kernel
                              omega
                            · have h:=meterCombined li ri P24SixTenD8X2X2X4L9.W P24SixTenD8X2X2X4L9.Z (lf.relaxBelow (bound:=P24SixTenD8X2X2X4L9.capW) (by change u.dirty≤2;omega) (by change u.hot≤8;omega)) (rf.relaxBelow (bound:=P24SixTenD8X2X2X4L9.capZ) (by change v.dirty≤2;omega) (by change v.hot≤8;omega)) lr rl P24SixTenD8X2X2X4L9.passW P24SixTenD8X2X2X4L9.passZ
                              rw [P24SixTenD8X2X2X4L9.sumW,P24SixTenD8X2X2X4L9.sumZ] at h
                              have base:P24SixTenD8X2X2X4L9.W.limit l+P24SixTenD8X2X2X4L9.Z.limit r+(46:Int)<0:=by decide +kernel
                              omega
                        · have h:=meterCombined li ri P24SixTenD8X2X2X4L10.W P24SixTenD8X2X2X4L10.Z (lf.relaxBelow (bound:=P24SixTenD8X2X2X4L10.capW) (by change u.dirty≤2;omega) (by change u.hot≤8;omega)) (rf.relaxBelow (bound:=P24SixTenD8X2X2X4L10.capZ) (by change v.dirty≤2;omega) (by change v.hot≤8;omega)) lr rl P24SixTenD8X2X2X4L10.passW P24SixTenD8X2X2X4L10.passZ
                          rw [P24SixTenD8X2X2X4L10.sumW,P24SixTenD8X2X2X4L10.sumZ] at h
                          have base:P24SixTenD8X2X2X4L10.W.limit l+P24SixTenD8X2X2X4L10.Z.limit r+(-26:Int)<0:=by decide +kernel
                          omega
                  · have h:=meterCombined li ri P24SixTenD8X2X2X4L11.W P24SixTenD8X2X2X4L11.Z (lf.relaxBelow (bound:=P24SixTenD8X2X2X4L11.capW) (by change u.dirty≤2;omega) (by change u.hot≤8;omega)) (rf.relaxBelow (bound:=P24SixTenD8X2X2X4L11.capZ) (by change v.dirty≤2;omega) (by change v.hot≤8;omega)) lr rl P24SixTenD8X2X2X4L11.passW P24SixTenD8X2X2X4L11.passZ
                    rw [P24SixTenD8X2X2X4L11.sumW,P24SixTenD8X2X2X4L11.sumZ] at h
                    have base:P24SixTenD8X2X2X4L11.W.limit l+P24SixTenD8X2X2X4L11.Z.limit r+(-114:Int)<0:=by decide +kernel
                    omega
          · have h:=meterCombined li ri P24SixTenD8X2X2X4L12.W P24SixTenD8X2X2X4L12.Z (lf.relaxBelow (bound:=P24SixTenD8X2X2X4L12.capW) (by change u.dirty≤2;omega) (by change u.hot≤8;omega)) (rf.relaxBelow (bound:=P24SixTenD8X2X2X4L12.capZ) (by change v.dirty≤2;omega) (by change v.hot≤8;omega)) lr rl P24SixTenD8X2X2X4L12.passW P24SixTenD8X2X2X4L12.passZ
            rw [P24SixTenD8X2X2X4L12.sumW,P24SixTenD8X2X2X4L12.sumZ] at h
            have base:P24SixTenD8X2X2X4L12.W.limit l+P24SixTenD8X2X2X4L12.Z.limit r+(-6:Int)<0:=by decide +kernel
            omega
        · have h:=meterCombined li ri P24SixTenD8X2X2X4L13.W P24SixTenD8X2X2X4L13.Z (lf.relaxBelow (bound:=P24SixTenD8X2X2X4L13.capW) (by change u.dirty≤2;omega) (by change u.hot≤8;omega)) (rf.relaxBelow (bound:=P24SixTenD8X2X2X4L13.capZ) (by change v.dirty≤2;omega) (by change v.hot≤8;omega)) lr rl P24SixTenD8X2X2X4L13.passW P24SixTenD8X2X2X4L13.passZ
          rw [P24SixTenD8X2X2X4L13.sumW,P24SixTenD8X2X2X4L13.sumZ] at h
          have base:P24SixTenD8X2X2X4L13.W.limit l+P24SixTenD8X2X2X4L13.Z.limit r+(-4:Int)<0:=by decide +kernel
          omega
      · have h:=meterCombined li ri P24SixTenD8X2X2X4L14.W P24SixTenD8X2X2X4L14.Z (lf.relaxBelow (bound:=P24SixTenD8X2X2X4L14.capW) (by change u.dirty≤2;omega) (by change u.hot≤8;omega)) (rf.relaxBelow (bound:=P24SixTenD8X2X2X4L14.capZ) (by change v.dirty≤2;omega) (by change v.hot≤8;omega)) lr rl P24SixTenD8X2X2X4L14.passW P24SixTenD8X2X2X4L14.passZ
        rw [P24SixTenD8X2X2X4L14.sumW,P24SixTenD8X2X2X4L14.sumZ] at h
        have base:P24SixTenD8X2X2X4L14.W.limit l+P24SixTenD8X2X2X4L14.Z.limit r+(42:Int)<0:=by decide +kernel
        omega
  · have h:=meterCombined li ri P24SixTenD8X2X2X4L15.W P24SixTenD8X2X2X4L15.Z (lf.relaxBelow (bound:=P24SixTenD8X2X2X4L15.capW) (by change u.dirty≤2;omega) (by change u.hot≤8;omega)) (rf.relaxBelow (bound:=P24SixTenD8X2X2X4L15.capZ) (by change v.dirty≤2;omega) (by change v.hot≤8;omega)) lr rl P24SixTenD8X2X2X4L15.passW P24SixTenD8X2X2X4L15.passZ
    rw [P24SixTenD8X2X2X4L15.sumW,P24SixTenD8X2X2X4L15.sumZ] at h
    have base:P24SixTenD8X2X2X4L15.W.limit l+P24SixTenD8X2X2X4L15.Z.limit r+(-902:Int)<0:=by decide +kernel
    omega
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD8X2X2X4
#print axioms Cached8101.Cross.BlockBudget.Front21.P24SixTenD8X2X2X4.no
