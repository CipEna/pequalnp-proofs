import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1L0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1L1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1L2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1L3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1L4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1L5
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1L6
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1L7
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1L8
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1L9
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1L10
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1L11
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1L12
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1L13
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1L14
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1L15
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1L16
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1L17
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1L18
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1L19
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1L20
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1L21
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1L22
namespace Cached8101.Cross.BlockBudget.Front21.P23D11X1X3X1
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D11X1X3X1Base
theorem no:signedCase l r:=by
  intro L R u v li ri lr rl lf rf oc pc lpr rpr
  have lc:=rf.caps;have rc:=lf.caps
  change u.dirty≤3 ∧ u.hot≤11 at lc
  change v.dirty≤1 ∧ v.hot≤11 at rc
  change L.total mixedUseFn+R.total mixedFringeFn≤1 at oc
  change R.total mixedUseFn+L.total mixedFringeFn≤1 at pc
  have h00:R.total fringeFeeFn+(u.dirty:Int)≤3:=rf.fringe
  have h01:R.total primaryFringeFn+(u.dirty:Int)≤3:=rpr.fringe
  have h10:R.total tagFeeFn+(u.hot:Int)≤11:=rf.tag
  have h11:R.total primaryTagFn+(u.hot:Int)≤11:=rpr.tag
  have h20:L.total fringeFeeFn+(v.dirty:Int)≤1:=lf.fringe
  have h21:L.total primaryFringeFn+(v.dirty:Int)≤1:=lpr.fringe
  have h30:L.total tagFeeFn+(v.hot:Int)≤11:=lf.tag
  have h31:L.total primaryTagFn+(v.hot:Int)≤11:=lpr.tag
  by_cases h0:u.dirty≤1
  · have h:=meterCombined li ri P23D11X1X3X1L0.W P23D11X1X3X1L0.Z (lf.relaxBelow (bound:=P23D11X1X3X1L0.capW) (by change u.dirty≤1;omega) (by change u.hot≤11;omega)) (rf.relaxBelow (bound:=P23D11X1X3X1L0.capZ) (by change v.dirty≤1;omega) (by change v.hot≤11;omega)) lr rl P23D11X1X3X1L0.passW P23D11X1X3X1L0.passZ
    rw [P23D11X1X3X1L0.sumW,P23D11X1X3X1L0.sumZ] at h
    have base:P23D11X1X3X1L0.W.limit l+P23D11X1X3X1L0.Z.limit r+(0:Int)<0:=by decide +kernel
    omega
  · by_cases h1:L.total probe0≤0
    · have h:=meterCombined li ri P23D11X1X3X1L1.W P23D11X1X3X1L1.Z (lf.relaxBelow (bound:=P23D11X1X3X1L1.capW) (by change u.dirty≤3;omega) (by change u.hot≤11;omega)) (rf.relaxBelow (bound:=P23D11X1X3X1L1.capZ) (by change v.dirty≤1;omega) (by change v.hot≤11;omega)) lr rl P23D11X1X3X1L1.passW P23D11X1X3X1L1.passZ
      rw [P23D11X1X3X1L1.sumW,P23D11X1X3X1L1.sumZ] at h
      have base:P23D11X1X3X1L1.W.limit l+P23D11X1X3X1L1.Z.limit r+(0:Int)<0:=by decide +kernel
      omega
    · by_cases h2:u.dirty≤2
      · by_cases h3:R.total probe1≤0
        · by_cases h4:R.total probe2≤2
          · have h:=meterCombined li ri P23D11X1X3X1L2.W P23D11X1X3X1L2.Z (lf.relaxBelow (bound:=P23D11X1X3X1L2.capW) (by change u.dirty≤2;omega) (by change u.hot≤11;omega)) (rf.relaxBelow (bound:=P23D11X1X3X1L2.capZ) (by change v.dirty≤1;omega) (by change v.hot≤11;omega)) lr rl P23D11X1X3X1L2.passW P23D11X1X3X1L2.passZ
            rw [P23D11X1X3X1L2.sumW,P23D11X1X3X1L2.sumZ] at h
            have base:P23D11X1X3X1L2.W.limit l+P23D11X1X3X1L2.Z.limit r+(12:Int)<0:=by decide +kernel
            omega
          · by_cases h5:R.total probe3≤2
            · by_cases h6:L.total probe4≤1
              · by_cases h7:R.total probe5≤0
                · by_cases h8:L.total probe6≤1
                  · have h:=meterCombined li ri P23D11X1X3X1L3.W P23D11X1X3X1L3.Z (lf.relaxBelow (bound:=P23D11X1X3X1L3.capW) (by change u.dirty≤2;omega) (by change u.hot≤11;omega)) (rf.relaxBelow (bound:=P23D11X1X3X1L3.capZ) (by change v.dirty≤1;omega) (by change v.hot≤11;omega)) lr rl P23D11X1X3X1L3.passW P23D11X1X3X1L3.passZ
                    rw [P23D11X1X3X1L3.sumW,P23D11X1X3X1L3.sumZ] at h
                    have base:P23D11X1X3X1L3.W.limit l+P23D11X1X3X1L3.Z.limit r+(2:Int)<0:=by decide +kernel
                    omega
                  · by_cases h9:L.total probe7≤0
                    · by_cases h10:L.total probe8≤0
                      · have h:=meterCombined li ri P23D11X1X3X1L4.W P23D11X1X3X1L4.Z (lf.relaxBelow (bound:=P23D11X1X3X1L4.capW) (by change u.dirty≤2;omega) (by change u.hot≤11;omega)) (rf.relaxBelow (bound:=P23D11X1X3X1L4.capZ) (by change v.dirty≤1;omega) (by change v.hot≤11;omega)) lr rl P23D11X1X3X1L4.passW P23D11X1X3X1L4.passZ
                        rw [P23D11X1X3X1L4.sumW,P23D11X1X3X1L4.sumZ] at h
                        have base:P23D11X1X3X1L4.W.limit l+P23D11X1X3X1L4.Z.limit r+(0:Int)<0:=by decide +kernel
                        omega
                      · have h:=meterCombined li ri P23D11X1X3X1L5.W P23D11X1X3X1L5.Z (lf.relaxBelow (bound:=P23D11X1X3X1L5.capW) (by change u.dirty≤2;omega) (by change u.hot≤11;omega)) (rf.relaxBelow (bound:=P23D11X1X3X1L5.capZ) (by change v.dirty≤1;omega) (by change v.hot≤11;omega)) lr rl P23D11X1X3X1L5.passW P23D11X1X3X1L5.passZ
                        rw [P23D11X1X3X1L5.sumW,P23D11X1X3X1L5.sumZ] at h
                        have base:P23D11X1X3X1L5.W.limit l+P23D11X1X3X1L5.Z.limit r+(-361094:Int)<0:=by decide +kernel
                        omega
                    · have h:=meterCombined li ri P23D11X1X3X1L6.W P23D11X1X3X1L6.Z (lf.relaxBelow (bound:=P23D11X1X3X1L6.capW) (by change u.dirty≤2;omega) (by change u.hot≤11;omega)) (rf.relaxBelow (bound:=P23D11X1X3X1L6.capZ) (by change v.dirty≤1;omega) (by change v.hot≤11;omega)) lr rl P23D11X1X3X1L6.passW P23D11X1X3X1L6.passZ
                      rw [P23D11X1X3X1L6.sumW,P23D11X1X3X1L6.sumZ] at h
                      have base:P23D11X1X3X1L6.W.limit l+P23D11X1X3X1L6.Z.limit r+(-315:Int)<0:=by decide +kernel
                      omega
                · have h:=meterCombined li ri P23D11X1X3X1L7.W P23D11X1X3X1L7.Z (lf.relaxBelow (bound:=P23D11X1X3X1L7.capW) (by change u.dirty≤2;omega) (by change u.hot≤11;omega)) (rf.relaxBelow (bound:=P23D11X1X3X1L7.capZ) (by change v.dirty≤1;omega) (by change v.hot≤11;omega)) lr rl P23D11X1X3X1L7.passW P23D11X1X3X1L7.passZ
                  rw [P23D11X1X3X1L7.sumW,P23D11X1X3X1L7.sumZ] at h
                  have base:P23D11X1X3X1L7.W.limit l+P23D11X1X3X1L7.Z.limit r+(-7:Int)<0:=by decide +kernel
                  omega
              · have h:=meterCombined li ri P23D11X1X3X1L8.W P23D11X1X3X1L8.Z (lf.relaxBelow (bound:=P23D11X1X3X1L8.capW) (by change u.dirty≤2;omega) (by change u.hot≤11;omega)) (rf.relaxBelow (bound:=P23D11X1X3X1L8.capZ) (by change v.dirty≤1;omega) (by change v.hot≤11;omega)) lr rl P23D11X1X3X1L8.passW P23D11X1X3X1L8.passZ
                rw [P23D11X1X3X1L8.sumW,P23D11X1X3X1L8.sumZ] at h
                have base:P23D11X1X3X1L8.W.limit l+P23D11X1X3X1L8.Z.limit r+(-97878:Int)<0:=by decide +kernel
                omega
            · have h:=meterCombined li ri P23D11X1X3X1L9.W P23D11X1X3X1L9.Z (lf.relaxBelow (bound:=P23D11X1X3X1L9.capW) (by change u.dirty≤2;omega) (by change u.hot≤11;omega)) (rf.relaxBelow (bound:=P23D11X1X3X1L9.capZ) (by change v.dirty≤1;omega) (by change v.hot≤11;omega)) lr rl P23D11X1X3X1L9.passW P23D11X1X3X1L9.passZ
              rw [P23D11X1X3X1L9.sumW,P23D11X1X3X1L9.sumZ] at h
              have base:P23D11X1X3X1L9.W.limit l+P23D11X1X3X1L9.Z.limit r+(-828496:Int)<0:=by decide +kernel
              omega
        · by_cases h4:R.total probe9≤1
          · have h:=meterCombined li ri P23D11X1X3X1L10.W P23D11X1X3X1L10.Z (lf.relaxBelow (bound:=P23D11X1X3X1L10.capW) (by change u.dirty≤2;omega) (by change u.hot≤11;omega)) (rf.relaxBelow (bound:=P23D11X1X3X1L10.capZ) (by change v.dirty≤1;omega) (by change v.hot≤11;omega)) lr rl P23D11X1X3X1L10.passW P23D11X1X3X1L10.passZ
            rw [P23D11X1X3X1L10.sumW,P23D11X1X3X1L10.sumZ] at h
            have base:P23D11X1X3X1L10.W.limit l+P23D11X1X3X1L10.Z.limit r+(22708:Int)<0:=by decide +kernel
            omega
          · have h:=meterCombined li ri P23D11X1X3X1L11.W P23D11X1X3X1L11.Z (lf.relaxBelow (bound:=P23D11X1X3X1L11.capW) (by change u.dirty≤2;omega) (by change u.hot≤11;omega)) (rf.relaxBelow (bound:=P23D11X1X3X1L11.capZ) (by change v.dirty≤1;omega) (by change v.hot≤11;omega)) lr rl P23D11X1X3X1L11.passW P23D11X1X3X1L11.passZ
            rw [P23D11X1X3X1L11.sumW,P23D11X1X3X1L11.sumZ] at h
            have base:P23D11X1X3X1L11.W.limit l+P23D11X1X3X1L11.Z.limit r+(-6:Int)<0:=by decide +kernel
            omega
      · by_cases h3:L.total probe10≤1
        · have h:=meterCombined li ri P23D11X1X3X1L12.W P23D11X1X3X1L12.Z (lf.relaxBelow (bound:=P23D11X1X3X1L12.capW) (by change u.dirty≤3;omega) (by change u.hot≤11;omega)) (rf.relaxBelow (bound:=P23D11X1X3X1L12.capZ) (by change v.dirty≤1;omega) (by change v.hot≤11;omega)) lr rl P23D11X1X3X1L12.passW P23D11X1X3X1L12.passZ
          rw [P23D11X1X3X1L12.sumW,P23D11X1X3X1L12.sumZ] at h
          have base:P23D11X1X3X1L12.W.limit l+P23D11X1X3X1L12.Z.limit r+(824:Int)<0:=by decide +kernel
          omega
        · by_cases h4:L.total probe11≤0
          · by_cases h5:L.total probe8≤0
            · have h:=meterCombined li ri P23D11X1X3X1L13.W P23D11X1X3X1L13.Z (lf.relaxBelow (bound:=P23D11X1X3X1L13.capW) (by change u.dirty≤3;omega) (by change u.hot≤11;omega)) (rf.relaxBelow (bound:=P23D11X1X3X1L13.capZ) (by change v.dirty≤1;omega) (by change v.hot≤11;omega)) lr rl P23D11X1X3X1L13.passW P23D11X1X3X1L13.passZ
              rw [P23D11X1X3X1L13.sumW,P23D11X1X3X1L13.sumZ] at h
              have base:P23D11X1X3X1L13.W.limit l+P23D11X1X3X1L13.Z.limit r+(0:Int)<0:=by decide +kernel
              omega
            · have h:=meterCombined li ri P23D11X1X3X1L14.W P23D11X1X3X1L14.Z (lf.relaxBelow (bound:=P23D11X1X3X1L14.capW) (by change u.dirty≤3;omega) (by change u.hot≤11;omega)) (rf.relaxBelow (bound:=P23D11X1X3X1L14.capZ) (by change v.dirty≤1;omega) (by change v.hot≤11;omega)) lr rl P23D11X1X3X1L14.passW P23D11X1X3X1L14.passZ
              rw [P23D11X1X3X1L14.sumW,P23D11X1X3X1L14.sumZ] at h
              have base:P23D11X1X3X1L14.W.limit l+P23D11X1X3X1L14.Z.limit r+(-6:Int)<0:=by decide +kernel
              omega
          · by_cases h5:R.total probe12≤0
            · by_cases h6:R.total probe13≤1
              · by_cases h7:L.total probe14≤1
                · by_cases h8:L.total probe15≤0
                  · have h:=meterCombined li ri P23D11X1X3X1L15.W P23D11X1X3X1L15.Z (lf.relaxBelow (bound:=P23D11X1X3X1L15.capW) (by change u.dirty≤3;omega) (by change u.hot≤11;omega)) (rf.relaxBelow (bound:=P23D11X1X3X1L15.capZ) (by change v.dirty≤1;omega) (by change v.hot≤11;omega)) lr rl P23D11X1X3X1L15.passW P23D11X1X3X1L15.passZ
                    rw [P23D11X1X3X1L15.sumW,P23D11X1X3X1L15.sumZ] at h
                    have base:P23D11X1X3X1L15.W.limit l+P23D11X1X3X1L15.Z.limit r+(-2:Int)<0:=by decide +kernel
                    omega
                  · by_cases h9:R.total probe16≤0
                    · by_cases h10:R.total probe17≤1
                      · have h:=meterCombined li ri P23D11X1X3X1L16.W P23D11X1X3X1L16.Z (lf.relaxBelow (bound:=P23D11X1X3X1L16.capW) (by change u.dirty≤3;omega) (by change u.hot≤11;omega)) (rf.relaxBelow (bound:=P23D11X1X3X1L16.capZ) (by change v.dirty≤1;omega) (by change v.hot≤11;omega)) lr rl P23D11X1X3X1L16.passW P23D11X1X3X1L16.passZ
                        rw [P23D11X1X3X1L16.sumW,P23D11X1X3X1L16.sumZ] at h
                        have base:P23D11X1X3X1L16.W.limit l+P23D11X1X3X1L16.Z.limit r+(9037:Int)<0:=by decide +kernel
                        omega
                      · by_cases h11:L.total probe18≤3
                        · have h:=meterCombined li ri P23D11X1X3X1L17.W P23D11X1X3X1L17.Z (lf.relaxBelow (bound:=P23D11X1X3X1L17.capW) (by change u.dirty≤3;omega) (by change u.hot≤11;omega)) (rf.relaxBelow (bound:=P23D11X1X3X1L17.capZ) (by change v.dirty≤1;omega) (by change v.hot≤11;omega)) lr rl P23D11X1X3X1L17.passW P23D11X1X3X1L17.passZ
                          rw [P23D11X1X3X1L17.sumW,P23D11X1X3X1L17.sumZ] at h
                          have base:P23D11X1X3X1L17.W.limit l+P23D11X1X3X1L17.Z.limit r+(90320:Int)<0:=by decide +kernel
                          omega
                        · have h:=meterCombined li ri P23D11X1X3X1L18.W P23D11X1X3X1L18.Z (lf.relaxBelow (bound:=P23D11X1X3X1L18.capW) (by change u.dirty≤3;omega) (by change u.hot≤11;omega)) (rf.relaxBelow (bound:=P23D11X1X3X1L18.capZ) (by change v.dirty≤1;omega) (by change v.hot≤11;omega)) lr rl P23D11X1X3X1L18.passW P23D11X1X3X1L18.passZ
                          rw [P23D11X1X3X1L18.sumW,P23D11X1X3X1L18.sumZ] at h
                          have base:P23D11X1X3X1L18.W.limit l+P23D11X1X3X1L18.Z.limit r+(-8:Int)<0:=by decide +kernel
                          omega
                    · have h:=meterCombined li ri P23D11X1X3X1L19.W P23D11X1X3X1L19.Z (lf.relaxBelow (bound:=P23D11X1X3X1L19.capW) (by change u.dirty≤3;omega) (by change u.hot≤11;omega)) (rf.relaxBelow (bound:=P23D11X1X3X1L19.capZ) (by change v.dirty≤1;omega) (by change v.hot≤11;omega)) lr rl P23D11X1X3X1L19.passW P23D11X1X3X1L19.passZ
                      rw [P23D11X1X3X1L19.sumW,P23D11X1X3X1L19.sumZ] at h
                      have base:P23D11X1X3X1L19.W.limit l+P23D11X1X3X1L19.Z.limit r+(-6:Int)<0:=by decide +kernel
                      omega
                · have h:=meterCombined li ri P23D11X1X3X1L20.W P23D11X1X3X1L20.Z (lf.relaxBelow (bound:=P23D11X1X3X1L20.capW) (by change u.dirty≤3;omega) (by change u.hot≤11;omega)) (rf.relaxBelow (bound:=P23D11X1X3X1L20.capZ) (by change v.dirty≤1;omega) (by change v.hot≤11;omega)) lr rl P23D11X1X3X1L20.passW P23D11X1X3X1L20.passZ
                  rw [P23D11X1X3X1L20.sumW,P23D11X1X3X1L20.sumZ] at h
                  have base:P23D11X1X3X1L20.W.limit l+P23D11X1X3X1L20.Z.limit r+(-4:Int)<0:=by decide +kernel
                  omega
              · have h:=meterCombined li ri P23D11X1X3X1L21.W P23D11X1X3X1L21.Z (lf.relaxBelow (bound:=P23D11X1X3X1L21.capW) (by change u.dirty≤3;omega) (by change u.hot≤11;omega)) (rf.relaxBelow (bound:=P23D11X1X3X1L21.capZ) (by change v.dirty≤1;omega) (by change v.hot≤11;omega)) lr rl P23D11X1X3X1L21.passW P23D11X1X3X1L21.passZ
                rw [P23D11X1X3X1L21.sumW,P23D11X1X3X1L21.sumZ] at h
                have base:P23D11X1X3X1L21.W.limit l+P23D11X1X3X1L21.Z.limit r+(-5670588:Int)<0:=by decide +kernel
                omega
            · have h:=meterCombined li ri P23D11X1X3X1L22.W P23D11X1X3X1L22.Z (lf.relaxBelow (bound:=P23D11X1X3X1L22.capW) (by change u.dirty≤3;omega) (by change u.hot≤11;omega)) (rf.relaxBelow (bound:=P23D11X1X3X1L22.capZ) (by change v.dirty≤1;omega) (by change v.hot≤11;omega)) lr rl P23D11X1X3X1L22.passW P23D11X1X3X1L22.passZ
              rw [P23D11X1X3X1L22.sumW,P23D11X1X3X1L22.sumZ] at h
              have base:P23D11X1X3X1L22.W.limit l+P23D11X1X3X1L22.Z.limit r+(-226897:Int)<0:=by decide +kernel
              omega
end Cached8101.Cross.BlockBudget.Front21.P23D11X1X3X1
#print axioms Cached8101.Cross.BlockBudget.Front21.P23D11X1X3X1.no
