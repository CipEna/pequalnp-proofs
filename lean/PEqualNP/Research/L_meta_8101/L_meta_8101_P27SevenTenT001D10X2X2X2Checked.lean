import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D10X2X2X2CheckPart0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D10X2X2X2CheckPart1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D10X2X2X2CheckPart2
namespace Cached8101.Cross.BlockBudget.Front21.P27SevenTenT001D10X2X2X2
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P27SevenTenT001D10X2X2X2Base
theorem no:discountCase l r:=by
  intro L R u v li ri lr rl lf rf oc pc lpr rpr left right
  have lc:=rf.caps;have rc:=lf.caps
  change u.dirty≤2 ∧ u.hot≤10 at lc
  change v.dirty≤2 ∧ v.hot≤10 at rc
  change L.total mixedUseFn+R.total mixedFringeFn≤1 at oc
  change R.total mixedUseFn+L.total mixedFringeFn≤1 at pc
  have h00:R.total fringeFeeFn+(u.dirty:Int)≤2:=rf.fringe
  have h01:R.total primaryFringeFn+(u.dirty:Int)≤2:=rpr.fringe
  have h10:R.total tagFeeFn+(u.hot:Int)≤10:=rf.tag
  have h11:R.total primaryTagFn+(u.hot:Int)≤10:=rpr.tag
  have h20:L.total fringeFeeFn+(v.dirty:Int)≤2:=lf.fringe
  have h21:L.total primaryFringeFn+(v.dirty:Int)≤2:=lpr.fringe
  have h30:L.total tagFeeFn+(v.hot:Int)≤10:=lf.tag
  have h31:L.total primaryTagFn+(v.hot:Int)≤10:=lpr.tag
  have slope0:L.total fringeDebit2≤6+R.total fringeRefund2:=left.fringe 2
  have slope1:L.total fringeDebit3≤8+R.total fringeRefund3:=left.fringe 3
  have slope2:L.total fringeDebit4≤10+R.total fringeRefund4:=left.fringe 4
  have slope3:R.total fringeDebit1≤4+L.total fringeRefund1:=right.fringe 1
  have slope4:R.total fringeDebit2≤6+L.total fringeRefund2:=right.fringe 2
  have slope5:R.total tagDebit2≤14+L.total tagRefund2:=right.tag 2
  have slope6:R.total fringeDebit4≤10+L.total fringeRefund4:=right.fringe 4
  by_cases h0:R.total probe0≤1
  · have h:=meterCombined li ri P27SevenTenT001D10X2X2X2L0.W P27SevenTenT001D10X2X2X2L0.Z (lf.relaxBelow (bound:=P27SevenTenT001D10X2X2X2L0.capW) (by change u.dirty≤2;omega) (by change u.hot≤10;omega)) (rf.relaxBelow (bound:=P27SevenTenT001D10X2X2X2L0.capZ) (by change v.dirty≤2;omega) (by change v.hot≤10;omega)) lr rl P27SevenTenT001D10X2X2X2L0.passW P27SevenTenT001D10X2X2X2L0.passZ
    rw [P27SevenTenT001D10X2X2X2L0.sumW,P27SevenTenT001D10X2X2X2L0.sumZ] at h
    have base:P27SevenTenT001D10X2X2X2L0.W.limit l+P27SevenTenT001D10X2X2X2L0.Z.limit r+(234:Int)<0:=by decide +kernel
    omega
  · by_cases h1:v.dirty≤1
    · have h:=meterCombined li ri P27SevenTenT001D10X2X2X2L1.W P27SevenTenT001D10X2X2X2L1.Z (lf.relaxBelow (bound:=P27SevenTenT001D10X2X2X2L1.capW) (by change u.dirty≤2;omega) (by change u.hot≤10;omega)) (rf.relaxBelow (bound:=P27SevenTenT001D10X2X2X2L1.capZ) (by change v.dirty≤1;omega) (by change v.hot≤10;omega)) lr rl P27SevenTenT001D10X2X2X2L1.passW P27SevenTenT001D10X2X2X2L1.passZ
      rw [P27SevenTenT001D10X2X2X2L1.sumW,P27SevenTenT001D10X2X2X2L1.sumZ] at h
      have base:P27SevenTenT001D10X2X2X2L1.W.limit l+P27SevenTenT001D10X2X2X2L1.Z.limit r+(-1373416:Int)<0:=by decide +kernel
      omega
    · by_cases h2:L.total probe1≤0
      · have h:=meterCombined li ri P27SevenTenT001D10X2X2X2L2.W P27SevenTenT001D10X2X2X2L2.Z (lf.relaxBelow (bound:=P27SevenTenT001D10X2X2X2L2.capW) (by change u.dirty≤2;omega) (by change u.hot≤10;omega)) (rf.relaxBelow (bound:=P27SevenTenT001D10X2X2X2L2.capZ) (by change v.dirty≤2;omega) (by change v.hot≤10;omega)) lr rl P27SevenTenT001D10X2X2X2L2.passW P27SevenTenT001D10X2X2X2L2.passZ
        rw [P27SevenTenT001D10X2X2X2L2.sumW,P27SevenTenT001D10X2X2X2L2.sumZ] at h
        have base:P27SevenTenT001D10X2X2X2L2.W.limit l+P27SevenTenT001D10X2X2X2L2.Z.limit r+(0:Int)<0:=by decide +kernel
        omega
      · by_cases h3:L.total probe2≤1
        · by_cases h4:R.total probe3≤0
          · have h:=meterCombined li ri P27SevenTenT001D10X2X2X2L3.W P27SevenTenT001D10X2X2X2L3.Z (lf.relaxBelow (bound:=P27SevenTenT001D10X2X2X2L3.capW) (by change u.dirty≤2;omega) (by change u.hot≤10;omega)) (rf.relaxBelow (bound:=P27SevenTenT001D10X2X2X2L3.capZ) (by change v.dirty≤2;omega) (by change v.hot≤10;omega)) lr rl P27SevenTenT001D10X2X2X2L3.passW P27SevenTenT001D10X2X2X2L3.passZ
            rw [P27SevenTenT001D10X2X2X2L3.sumW,P27SevenTenT001D10X2X2X2L3.sumZ] at h
            have base:P27SevenTenT001D10X2X2X2L3.W.limit l+P27SevenTenT001D10X2X2X2L3.Z.limit r+(-41304:Int)<0:=by decide +kernel
            omega
          · by_cases h5:L.total probe4≤1
            · have h:=meterCombined li ri P27SevenTenT001D10X2X2X2L4.W P27SevenTenT001D10X2X2X2L4.Z (lf.relaxBelow (bound:=P27SevenTenT001D10X2X2X2L4.capW) (by change u.dirty≤2;omega) (by change u.hot≤10;omega)) (rf.relaxBelow (bound:=P27SevenTenT001D10X2X2X2L4.capZ) (by change v.dirty≤2;omega) (by change v.hot≤10;omega)) lr rl P27SevenTenT001D10X2X2X2L4.passW P27SevenTenT001D10X2X2X2L4.passZ
              rw [P27SevenTenT001D10X2X2X2L4.sumW,P27SevenTenT001D10X2X2X2L4.sumZ] at h
              have base:P27SevenTenT001D10X2X2X2L4.W.limit l+P27SevenTenT001D10X2X2X2L4.Z.limit r+(-5209:Int)<0:=by decide +kernel
              omega
            · have h:=meterCombined li ri P27SevenTenT001D10X2X2X2L5.W P27SevenTenT001D10X2X2X2L5.Z (lf.relaxBelow (bound:=P27SevenTenT001D10X2X2X2L5.capW) (by change u.dirty≤2;omega) (by change u.hot≤10;omega)) (rf.relaxBelow (bound:=P27SevenTenT001D10X2X2X2L5.capZ) (by change v.dirty≤2;omega) (by change v.hot≤10;omega)) lr rl P27SevenTenT001D10X2X2X2L5.passW P27SevenTenT001D10X2X2X2L5.passZ
              rw [P27SevenTenT001D10X2X2X2L5.sumW,P27SevenTenT001D10X2X2X2L5.sumZ] at h
              have base:P27SevenTenT001D10X2X2X2L5.W.limit l+P27SevenTenT001D10X2X2X2L5.Z.limit r+(-17566:Int)<0:=by decide +kernel
              omega
        · have h:=meterCombined li ri P27SevenTenT001D10X2X2X2L6.W P27SevenTenT001D10X2X2X2L6.Z (lf.relaxBelow (bound:=P27SevenTenT001D10X2X2X2L6.capW) (by change u.dirty≤2;omega) (by change u.hot≤10;omega)) (rf.relaxBelow (bound:=P27SevenTenT001D10X2X2X2L6.capZ) (by change v.dirty≤2;omega) (by change v.hot≤10;omega)) lr rl P27SevenTenT001D10X2X2X2L6.passW P27SevenTenT001D10X2X2X2L6.passZ
          rw [P27SevenTenT001D10X2X2X2L6.sumW,P27SevenTenT001D10X2X2X2L6.sumZ] at h
          have base:P27SevenTenT001D10X2X2X2L6.W.limit l+P27SevenTenT001D10X2X2X2L6.Z.limit r+(-40:Int)<0:=by decide +kernel
          omega
end Cached8101.Cross.BlockBudget.Front21.P27SevenTenT001D10X2X2X2
#print axioms Cached8101.Cross.BlockBudget.Front21.P27SevenTenT001D10X2X2X2.no
