import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD7X3X3X3CheckPart0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD7X3X3X3CheckPart1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD7X3X3X3CheckPart2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD7X3X3X3CheckPart3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD7X3X3X3CheckPart4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD7X3X3X3CheckPart5
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD7X3X3X3CheckPart6
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD7X3X3X3CheckPart7
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD7X3X3X3CheckPart8
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD7X3X3X3CheckPart9
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24SixTenD7X3X3X3Base
theorem no:spillCase l r:=by
  intro L R u v li ri lr rl lf rf oc pc lpr rpr left right leftSpill rightSpill
  have lc:=rf.caps;have rc:=lf.caps
  change u.dirty≤3 ∧ u.hot≤7 at lc
  change v.dirty≤3 ∧ v.hot≤7 at rc
  change L.total mixedUseFn+R.total mixedFringeFn≤0 at oc
  change R.total mixedUseFn+L.total mixedFringeFn≤0 at pc
  have h00:R.total fringeFeeFn+(u.dirty:Int)≤3:=rf.fringe
  have h01:R.total primaryFringeFn+(u.dirty:Int)≤3:=rpr.fringe
  have h10:R.total tagFeeFn+(u.hot:Int)≤7:=rf.tag
  have h11:R.total primaryTagFn+(u.hot:Int)≤7:=rpr.tag
  have h20:L.total fringeFeeFn+(v.dirty:Int)≤3:=lf.fringe
  have h21:L.total primaryFringeFn+(v.dirty:Int)≤3:=lpr.fringe
  have h30:L.total tagFeeFn+(v.hot:Int)≤7:=lf.tag
  have h31:L.total primaryTagFn+(v.hot:Int)≤7:=lpr.tag
  have slope0:L.total fringeDebit2≤9+R.total fringeRefund2:=left.fringe 2
  have slope1:L.total fringeDebit4≤15+R.total fringeRefund4:=left.fringe 4
  have slope2:R.total tagSpillFn≤7:=rightSpill (by decide)
  have slope3:R.total fringeDebit1≤6+L.total fringeRefund1:=right.fringe 1
  have slope4:R.total fringeDebit2≤9+L.total fringeRefund2:=right.fringe 2
  have slope5:R.total tagDebit2≤13+L.total tagRefund2:=right.tag 2
  have slope6:R.total fringeDebit3≤12+L.total fringeRefund3:=right.fringe 3
  have slope7:R.total fringeDebit4≤15+L.total fringeRefund4:=right.fringe 4
  by_cases h0:v.dirty≤2
  · have h:=meterCombined li ri P24SixTenD7X3X3X3L0.W P24SixTenD7X3X3X3L0.Z (lf.relaxBelow (bound:=P24SixTenD7X3X3X3L0.capW) (by change u.dirty≤3;omega) (by change u.hot≤7;omega)) (rf.relaxBelow (bound:=P24SixTenD7X3X3X3L0.capZ) (by change v.dirty≤2;omega) (by change v.hot≤7;omega)) lr rl P24SixTenD7X3X3X3L0.passW P24SixTenD7X3X3X3L0.passZ
    rw [P24SixTenD7X3X3X3L0.sumW,P24SixTenD7X3X3X3L0.sumZ] at h
    have base:P24SixTenD7X3X3X3L0.W.limit l+P24SixTenD7X3X3X3L0.Z.limit r+(0:Int)<0:=by decide +kernel
    omega
  · by_cases h1:R.total probe0≤1
    · have h:=meterCombined li ri P24SixTenD7X3X3X3L1.W P24SixTenD7X3X3X3L1.Z (lf.relaxBelow (bound:=P24SixTenD7X3X3X3L1.capW) (by change u.dirty≤3;omega) (by change u.hot≤7;omega)) (rf.relaxBelow (bound:=P24SixTenD7X3X3X3L1.capZ) (by change v.dirty≤3;omega) (by change v.hot≤7;omega)) lr rl P24SixTenD7X3X3X3L1.passW P24SixTenD7X3X3X3L1.passZ
      rw [P24SixTenD7X3X3X3L1.sumW,P24SixTenD7X3X3X3L1.sumZ] at h
      have base:P24SixTenD7X3X3X3L1.W.limit l+P24SixTenD7X3X3X3L1.Z.limit r+(3:Int)<0:=by decide +kernel
      omega
    · by_cases h2:L.total probe1≤1
      · have h:=meterCombined li ri P24SixTenD7X3X3X3L2.W P24SixTenD7X3X3X3L2.Z (lf.relaxBelow (bound:=P24SixTenD7X3X3X3L2.capW) (by change u.dirty≤3;omega) (by change u.hot≤7;omega)) (rf.relaxBelow (bound:=P24SixTenD7X3X3X3L2.capZ) (by change v.dirty≤3;omega) (by change v.hot≤7;omega)) lr rl P24SixTenD7X3X3X3L2.passW P24SixTenD7X3X3X3L2.passZ
        rw [P24SixTenD7X3X3X3L2.sumW,P24SixTenD7X3X3X3L2.sumZ] at h
        have base:P24SixTenD7X3X3X3L2.W.limit l+P24SixTenD7X3X3X3L2.Z.limit r+(3:Int)<0:=by decide +kernel
        omega
      · by_cases h3:u.hot≤1
        · have h:=meterCombined li ri P24SixTenD7X3X3X3L3.W P24SixTenD7X3X3X3L3.Z (lf.relaxBelow (bound:=P24SixTenD7X3X3X3L3.capW) (by change u.dirty≤3;omega) (by change u.hot≤1;omega)) (rf.relaxBelow (bound:=P24SixTenD7X3X3X3L3.capZ) (by change v.dirty≤3;omega) (by change v.hot≤7;omega)) lr rl P24SixTenD7X3X3X3L3.passW P24SixTenD7X3X3X3L3.passZ
          rw [P24SixTenD7X3X3X3L3.sumW,P24SixTenD7X3X3X3L3.sumZ] at h
          have base:P24SixTenD7X3X3X3L3.W.limit l+P24SixTenD7X3X3X3L3.Z.limit r+(0:Int)<0:=by decide +kernel
          omega
        · by_cases h4:v.hot≤1
          · have h:=meterCombined li ri P24SixTenD7X3X3X3L4.W P24SixTenD7X3X3X3L4.Z (lf.relaxBelow (bound:=P24SixTenD7X3X3X3L4.capW) (by change u.dirty≤3;omega) (by change u.hot≤7;omega)) (rf.relaxBelow (bound:=P24SixTenD7X3X3X3L4.capZ) (by change v.dirty≤3;omega) (by change v.hot≤1;omega)) lr rl P24SixTenD7X3X3X3L4.passW P24SixTenD7X3X3X3L4.passZ
            rw [P24SixTenD7X3X3X3L4.sumW,P24SixTenD7X3X3X3L4.sumZ] at h
            have base:P24SixTenD7X3X3X3L4.W.limit l+P24SixTenD7X3X3X3L4.Z.limit r+(0:Int)<0:=by decide +kernel
            omega
          · by_cases h5:R.total probe2≤2
            · have h:=meterCombined li ri P24SixTenD7X3X3X3L5.W P24SixTenD7X3X3X3L5.Z (lf.relaxBelow (bound:=P24SixTenD7X3X3X3L5.capW) (by change u.dirty≤3;omega) (by change u.hot≤7;omega)) (rf.relaxBelow (bound:=P24SixTenD7X3X3X3L5.capZ) (by change v.dirty≤3;omega) (by change v.hot≤7;omega)) lr rl P24SixTenD7X3X3X3L5.passW P24SixTenD7X3X3X3L5.passZ
              rw [P24SixTenD7X3X3X3L5.sumW,P24SixTenD7X3X3X3L5.sumZ] at h
              have base:P24SixTenD7X3X3X3L5.W.limit l+P24SixTenD7X3X3X3L5.Z.limit r+(147:Int)<0:=by decide +kernel
              omega
            · by_cases h6:R.total probe3≤0
              · by_cases h7:L.total probe4≤0
                · by_cases h8:L.total probe5≤0
                  · have h:=meterCombined li ri P24SixTenD7X3X3X3L6.W P24SixTenD7X3X3X3L6.Z (lf.relaxBelow (bound:=P24SixTenD7X3X3X3L6.capW) (by change u.dirty≤3;omega) (by change u.hot≤7;omega)) (rf.relaxBelow (bound:=P24SixTenD7X3X3X3L6.capZ) (by change v.dirty≤3;omega) (by change v.hot≤7;omega)) lr rl P24SixTenD7X3X3X3L6.passW P24SixTenD7X3X3X3L6.passZ
                    rw [P24SixTenD7X3X3X3L6.sumW,P24SixTenD7X3X3X3L6.sumZ] at h
                    have base:P24SixTenD7X3X3X3L6.W.limit l+P24SixTenD7X3X3X3L6.Z.limit r+(0:Int)<0:=by decide +kernel
                    omega
                  · by_cases h9:u.dirty≤1
                    · have h:=meterCombined li ri P24SixTenD7X3X3X3L7.W P24SixTenD7X3X3X3L7.Z (lf.relaxBelow (bound:=P24SixTenD7X3X3X3L7.capW) (by change u.dirty≤1;omega) (by change u.hot≤7;omega)) (rf.relaxBelow (bound:=P24SixTenD7X3X3X3L7.capZ) (by change v.dirty≤3;omega) (by change v.hot≤7;omega)) lr rl P24SixTenD7X3X3X3L7.passW P24SixTenD7X3X3X3L7.passZ
                      rw [P24SixTenD7X3X3X3L7.sumW,P24SixTenD7X3X3X3L7.sumZ] at h
                      have base:P24SixTenD7X3X3X3L7.W.limit l+P24SixTenD7X3X3X3L7.Z.limit r+(5:Int)<0:=by decide +kernel
                      omega
                    · by_cases h10:u.dirty≤2
                      · by_cases h11:v.hot≤2
                        · have h:=meterCombined li ri P24SixTenD7X3X3X3L8.W P24SixTenD7X3X3X3L8.Z (lf.relaxBelow (bound:=P24SixTenD7X3X3X3L8.capW) (by change u.dirty≤2;omega) (by change u.hot≤7;omega)) (rf.relaxBelow (bound:=P24SixTenD7X3X3X3L8.capZ) (by change v.dirty≤3;omega) (by change v.hot≤2;omega)) lr rl P24SixTenD7X3X3X3L8.passW P24SixTenD7X3X3X3L8.passZ
                          rw [P24SixTenD7X3X3X3L8.sumW,P24SixTenD7X3X3X3L8.sumZ] at h
                          have base:P24SixTenD7X3X3X3L8.W.limit l+P24SixTenD7X3X3X3L8.Z.limit r+(-23:Int)<0:=by decide +kernel
                          omega
                        · have h:=meterCombined li ri P24SixTenD7X3X3X3L9.W P24SixTenD7X3X3X3L9.Z (lf.relaxBelow (bound:=P24SixTenD7X3X3X3L9.capW) (by change u.dirty≤2;omega) (by change u.hot≤7;omega)) (rf.relaxBelow (bound:=P24SixTenD7X3X3X3L9.capZ) (by change v.dirty≤3;omega) (by change v.hot≤7;omega)) lr rl P24SixTenD7X3X3X3L9.passW P24SixTenD7X3X3X3L9.passZ
                          rw [P24SixTenD7X3X3X3L9.sumW,P24SixTenD7X3X3X3L9.sumZ] at h
                          have base:P24SixTenD7X3X3X3L9.W.limit l+P24SixTenD7X3X3X3L9.Z.limit r+(3:Int)<0:=by decide +kernel
                          omega
                      · by_cases h11:R.total probe6≤0
                        · by_cases h12:R.total probe7≤0
                          · by_cases h13:v.hot≤2
                            · have h:=meterCombined li ri P24SixTenD7X3X3X3L10.W P24SixTenD7X3X3X3L10.Z (lf.relaxBelow (bound:=P24SixTenD7X3X3X3L10.capW) (by change u.dirty≤3;omega) (by change u.hot≤7;omega)) (rf.relaxBelow (bound:=P24SixTenD7X3X3X3L10.capZ) (by change v.dirty≤3;omega) (by change v.hot≤2;omega)) lr rl P24SixTenD7X3X3X3L10.passW P24SixTenD7X3X3X3L10.passZ
                              rw [P24SixTenD7X3X3X3L10.sumW,P24SixTenD7X3X3X3L10.sumZ] at h
                              have base:P24SixTenD7X3X3X3L10.W.limit l+P24SixTenD7X3X3X3L10.Z.limit r+(-148568:Int)<0:=by decide +kernel
                              omega
                            · by_cases h14:L.total probe8≤1
                              · by_cases h15:u.hot≤2
                                · have h:=meterCombined li ri P24SixTenD7X3X3X3L11.W P24SixTenD7X3X3X3L11.Z (lf.relaxBelow (bound:=P24SixTenD7X3X3X3L11.capW) (by change u.dirty≤3;omega) (by change u.hot≤2;omega)) (rf.relaxBelow (bound:=P24SixTenD7X3X3X3L11.capZ) (by change v.dirty≤3;omega) (by change v.hot≤7;omega)) lr rl P24SixTenD7X3X3X3L11.passW P24SixTenD7X3X3X3L11.passZ
                                  rw [P24SixTenD7X3X3X3L11.sumW,P24SixTenD7X3X3X3L11.sumZ] at h
                                  have base:P24SixTenD7X3X3X3L11.W.limit l+P24SixTenD7X3X3X3L11.Z.limit r+(0:Int)<0:=by decide +kernel
                                  omega
                                · have h:=meterCombined li ri P24SixTenD7X3X3X3L12.W P24SixTenD7X3X3X3L12.Z (lf.relaxBelow (bound:=P24SixTenD7X3X3X3L12.capW) (by change u.dirty≤3;omega) (by change u.hot≤7;omega)) (rf.relaxBelow (bound:=P24SixTenD7X3X3X3L12.capZ) (by change v.dirty≤3;omega) (by change v.hot≤7;omega)) lr rl P24SixTenD7X3X3X3L12.passW P24SixTenD7X3X3X3L12.passZ
                                  rw [P24SixTenD7X3X3X3L12.sumW,P24SixTenD7X3X3X3L12.sumZ] at h
                                  have base:P24SixTenD7X3X3X3L12.W.limit l+P24SixTenD7X3X3X3L12.Z.limit r+(247:Int)<0:=by decide +kernel
                                  omega
                              · have h:=meterCombined li ri P24SixTenD7X3X3X3L13.W P24SixTenD7X3X3X3L13.Z (lf.relaxBelow (bound:=P24SixTenD7X3X3X3L13.capW) (by change u.dirty≤3;omega) (by change u.hot≤7;omega)) (rf.relaxBelow (bound:=P24SixTenD7X3X3X3L13.capZ) (by change v.dirty≤3;omega) (by change v.hot≤7;omega)) lr rl P24SixTenD7X3X3X3L13.passW P24SixTenD7X3X3X3L13.passZ
                                rw [P24SixTenD7X3X3X3L13.sumW,P24SixTenD7X3X3X3L13.sumZ] at h
                                have base:P24SixTenD7X3X3X3L13.W.limit l+P24SixTenD7X3X3X3L13.Z.limit r+(-1:Int)<0:=by decide +kernel
                                omega
                          · have h:=meterCombined li ri P24SixTenD7X3X3X3L14.W P24SixTenD7X3X3X3L14.Z (lf.relaxBelow (bound:=P24SixTenD7X3X3X3L14.capW) (by change u.dirty≤3;omega) (by change u.hot≤7;omega)) (rf.relaxBelow (bound:=P24SixTenD7X3X3X3L14.capZ) (by change v.dirty≤3;omega) (by change v.hot≤7;omega)) lr rl P24SixTenD7X3X3X3L14.passW P24SixTenD7X3X3X3L14.passZ
                            rw [P24SixTenD7X3X3X3L14.sumW,P24SixTenD7X3X3X3L14.sumZ] at h
                            have base:P24SixTenD7X3X3X3L14.W.limit l+P24SixTenD7X3X3X3L14.Z.limit r+(-63:Int)<0:=by decide +kernel
                            omega
                        · have h:=meterCombined li ri P24SixTenD7X3X3X3L15.W P24SixTenD7X3X3X3L15.Z (lf.relaxBelow (bound:=P24SixTenD7X3X3X3L15.capW) (by change u.dirty≤3;omega) (by change u.hot≤7;omega)) (rf.relaxBelow (bound:=P24SixTenD7X3X3X3L15.capZ) (by change v.dirty≤3;omega) (by change v.hot≤7;omega)) lr rl P24SixTenD7X3X3X3L15.passW P24SixTenD7X3X3X3L15.passZ
                          rw [P24SixTenD7X3X3X3L15.sumW,P24SixTenD7X3X3X3L15.sumZ] at h
                          have base:P24SixTenD7X3X3X3L15.W.limit l+P24SixTenD7X3X3X3L15.Z.limit r+(-9:Int)<0:=by decide +kernel
                          omega
                · by_cases h8:u.dirty≤1
                  · have h:=meterCombined li ri P24SixTenD7X3X3X3L16.W P24SixTenD7X3X3X3L16.Z (lf.relaxBelow (bound:=P24SixTenD7X3X3X3L16.capW) (by change u.dirty≤1;omega) (by change u.hot≤7;omega)) (rf.relaxBelow (bound:=P24SixTenD7X3X3X3L16.capZ) (by change v.dirty≤3;omega) (by change v.hot≤7;omega)) lr rl P24SixTenD7X3X3X3L16.passW P24SixTenD7X3X3X3L16.passZ
                    rw [P24SixTenD7X3X3X3L16.sumW,P24SixTenD7X3X3X3L16.sumZ] at h
                    have base:P24SixTenD7X3X3X3L16.W.limit l+P24SixTenD7X3X3X3L16.Z.limit r+(5:Int)<0:=by decide +kernel
                    omega
                  · by_cases h9:R.total probe9≤0
                    · by_cases h10:R.total probe10≤1
                      · by_cases h11:R.total probe11≤0
                        · by_cases h12:R.total probe12≤0
                          · by_cases h13:R.total probe13≤0
                            · by_cases h14:L.total probe14≤1
                              · by_cases h15:v.hot≤2
                                · have h:=meterCombined li ri P24SixTenD7X3X3X3L17.W P24SixTenD7X3X3X3L17.Z (lf.relaxBelow (bound:=P24SixTenD7X3X3X3L17.capW) (by change u.dirty≤3;omega) (by change u.hot≤7;omega)) (rf.relaxBelow (bound:=P24SixTenD7X3X3X3L17.capZ) (by change v.dirty≤3;omega) (by change v.hot≤2;omega)) lr rl P24SixTenD7X3X3X3L17.passW P24SixTenD7X3X3X3L17.passZ
                                  rw [P24SixTenD7X3X3X3L17.sumW,P24SixTenD7X3X3X3L17.sumZ] at h
                                  have base:P24SixTenD7X3X3X3L17.W.limit l+P24SixTenD7X3X3X3L17.Z.limit r+(-12473:Int)<0:=by decide +kernel
                                  omega
                                · by_cases h16:L.total probe8≤1
                                  · by_cases h17:u.hot≤2
                                    · have h:=meterCombined li ri P24SixTenD7X3X3X3L18.W P24SixTenD7X3X3X3L18.Z (lf.relaxBelow (bound:=P24SixTenD7X3X3X3L18.capW) (by change u.dirty≤3;omega) (by change u.hot≤2;omega)) (rf.relaxBelow (bound:=P24SixTenD7X3X3X3L18.capZ) (by change v.dirty≤3;omega) (by change v.hot≤7;omega)) lr rl P24SixTenD7X3X3X3L18.passW P24SixTenD7X3X3X3L18.passZ
                                      rw [P24SixTenD7X3X3X3L18.sumW,P24SixTenD7X3X3X3L18.sumZ] at h
                                      have base:P24SixTenD7X3X3X3L18.W.limit l+P24SixTenD7X3X3X3L18.Z.limit r+(0:Int)<0:=by decide +kernel
                                      omega
                                    · have h:=meterCombined li ri P24SixTenD7X3X3X3L19.W P24SixTenD7X3X3X3L19.Z (lf.relaxBelow (bound:=P24SixTenD7X3X3X3L19.capW) (by change u.dirty≤3;omega) (by change u.hot≤7;omega)) (rf.relaxBelow (bound:=P24SixTenD7X3X3X3L19.capZ) (by change v.dirty≤3;omega) (by change v.hot≤7;omega)) lr rl P24SixTenD7X3X3X3L19.passW P24SixTenD7X3X3X3L19.passZ
                                      rw [P24SixTenD7X3X3X3L19.sumW,P24SixTenD7X3X3X3L19.sumZ] at h
                                      have base:P24SixTenD7X3X3X3L19.W.limit l+P24SixTenD7X3X3X3L19.Z.limit r+(78:Int)<0:=by decide +kernel
                                      omega
                                  · have h:=meterCombined li ri P24SixTenD7X3X3X3L20.W P24SixTenD7X3X3X3L20.Z (lf.relaxBelow (bound:=P24SixTenD7X3X3X3L20.capW) (by change u.dirty≤3;omega) (by change u.hot≤7;omega)) (rf.relaxBelow (bound:=P24SixTenD7X3X3X3L20.capZ) (by change v.dirty≤3;omega) (by change v.hot≤7;omega)) lr rl P24SixTenD7X3X3X3L20.passW P24SixTenD7X3X3X3L20.passZ
                                    rw [P24SixTenD7X3X3X3L20.sumW,P24SixTenD7X3X3X3L20.sumZ] at h
                                    have base:P24SixTenD7X3X3X3L20.W.limit l+P24SixTenD7X3X3X3L20.Z.limit r+(-4:Int)<0:=by decide +kernel
                                    omega
                              · have h:=meterCombined li ri P24SixTenD7X3X3X3L21.W P24SixTenD7X3X3X3L21.Z (lf.relaxBelow (bound:=P24SixTenD7X3X3X3L21.capW) (by change u.dirty≤3;omega) (by change u.hot≤7;omega)) (rf.relaxBelow (bound:=P24SixTenD7X3X3X3L21.capZ) (by change v.dirty≤3;omega) (by change v.hot≤7;omega)) lr rl P24SixTenD7X3X3X3L21.passW P24SixTenD7X3X3X3L21.passZ
                                rw [P24SixTenD7X3X3X3L21.sumW,P24SixTenD7X3X3X3L21.sumZ] at h
                                have base:P24SixTenD7X3X3X3L21.W.limit l+P24SixTenD7X3X3X3L21.Z.limit r+(-4:Int)<0:=by decide +kernel
                                omega
                            · have h:=meterCombined li ri P24SixTenD7X3X3X3L22.W P24SixTenD7X3X3X3L22.Z (lf.relaxBelow (bound:=P24SixTenD7X3X3X3L22.capW) (by change u.dirty≤3;omega) (by change u.hot≤7;omega)) (rf.relaxBelow (bound:=P24SixTenD7X3X3X3L22.capZ) (by change v.dirty≤3;omega) (by change v.hot≤7;omega)) lr rl P24SixTenD7X3X3X3L22.passW P24SixTenD7X3X3X3L22.passZ
                              rw [P24SixTenD7X3X3X3L22.sumW,P24SixTenD7X3X3X3L22.sumZ] at h
                              have base:P24SixTenD7X3X3X3L22.W.limit l+P24SixTenD7X3X3X3L22.Z.limit r+(-299:Int)<0:=by decide +kernel
                              omega
                          · have h:=meterCombined li ri P24SixTenD7X3X3X3L23.W P24SixTenD7X3X3X3L23.Z (lf.relaxBelow (bound:=P24SixTenD7X3X3X3L23.capW) (by change u.dirty≤3;omega) (by change u.hot≤7;omega)) (rf.relaxBelow (bound:=P24SixTenD7X3X3X3L23.capZ) (by change v.dirty≤3;omega) (by change v.hot≤7;omega)) lr rl P24SixTenD7X3X3X3L23.passW P24SixTenD7X3X3X3L23.passZ
                            rw [P24SixTenD7X3X3X3L23.sumW,P24SixTenD7X3X3X3L23.sumZ] at h
                            have base:P24SixTenD7X3X3X3L23.W.limit l+P24SixTenD7X3X3X3L23.Z.limit r+(-8:Int)<0:=by decide +kernel
                            omega
                        · have h:=meterCombined li ri P24SixTenD7X3X3X3L24.W P24SixTenD7X3X3X3L24.Z (lf.relaxBelow (bound:=P24SixTenD7X3X3X3L24.capW) (by change u.dirty≤3;omega) (by change u.hot≤7;omega)) (rf.relaxBelow (bound:=P24SixTenD7X3X3X3L24.capZ) (by change v.dirty≤3;omega) (by change v.hot≤7;omega)) lr rl P24SixTenD7X3X3X3L24.passW P24SixTenD7X3X3X3L24.passZ
                          rw [P24SixTenD7X3X3X3L24.sumW,P24SixTenD7X3X3X3L24.sumZ] at h
                          have base:P24SixTenD7X3X3X3L24.W.limit l+P24SixTenD7X3X3X3L24.Z.limit r+(-63:Int)<0:=by decide +kernel
                          omega
                      · have h:=meterCombined li ri P24SixTenD7X3X3X3L25.W P24SixTenD7X3X3X3L25.Z (lf.relaxBelow (bound:=P24SixTenD7X3X3X3L25.capW) (by change u.dirty≤3;omega) (by change u.hot≤7;omega)) (rf.relaxBelow (bound:=P24SixTenD7X3X3X3L25.capZ) (by change v.dirty≤3;omega) (by change v.hot≤7;omega)) lr rl P24SixTenD7X3X3X3L25.passW P24SixTenD7X3X3X3L25.passZ
                        rw [P24SixTenD7X3X3X3L25.sumW,P24SixTenD7X3X3X3L25.sumZ] at h
                        have base:P24SixTenD7X3X3X3L25.W.limit l+P24SixTenD7X3X3X3L25.Z.limit r+(-9:Int)<0:=by decide +kernel
                        omega
                    · have h:=meterCombined li ri P24SixTenD7X3X3X3L26.W P24SixTenD7X3X3X3L26.Z (lf.relaxBelow (bound:=P24SixTenD7X3X3X3L26.capW) (by change u.dirty≤3;omega) (by change u.hot≤7;omega)) (rf.relaxBelow (bound:=P24SixTenD7X3X3X3L26.capZ) (by change v.dirty≤3;omega) (by change v.hot≤7;omega)) lr rl P24SixTenD7X3X3X3L26.passW P24SixTenD7X3X3X3L26.passZ
                      rw [P24SixTenD7X3X3X3L26.sumW,P24SixTenD7X3X3X3L26.sumZ] at h
                      have base:P24SixTenD7X3X3X3L26.W.limit l+P24SixTenD7X3X3X3L26.Z.limit r+(-108:Int)<0:=by decide +kernel
                      omega
              · have h:=meterCombined li ri P24SixTenD7X3X3X3L27.W P24SixTenD7X3X3X3L27.Z (lf.relaxBelow (bound:=P24SixTenD7X3X3X3L27.capW) (by change u.dirty≤3;omega) (by change u.hot≤7;omega)) (rf.relaxBelow (bound:=P24SixTenD7X3X3X3L27.capZ) (by change v.dirty≤3;omega) (by change v.hot≤7;omega)) lr rl P24SixTenD7X3X3X3L27.passW P24SixTenD7X3X3X3L27.passZ
                rw [P24SixTenD7X3X3X3L27.sumW,P24SixTenD7X3X3X3L27.sumZ] at h
                have base:P24SixTenD7X3X3X3L27.W.limit l+P24SixTenD7X3X3X3L27.Z.limit r+(-49:Int)<0:=by decide +kernel
                omega
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3
#print axioms Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3.no
