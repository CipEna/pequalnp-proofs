import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D9X3X2X2CheckPart0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D9X3X2X2CheckPart1
namespace Cached8101.Cross.BlockBudget.Front21.P27SevenTenT001D9X3X2X2
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P27SevenTenT001D9X3X2X2Base
theorem no:discountCase l r:=by
  intro L R u v li ri lr rl lf rf oc pc lpr rpr left right
  have lc:=rf.caps;have rc:=lf.caps
  change u.dirty≤2 ∧ u.hot≤9 at lc
  change v.dirty≤3 ∧ v.hot≤9 at rc
  change L.total mixedUseFn+R.total mixedFringeFn≤1 at oc
  change R.total mixedUseFn+L.total mixedFringeFn≤1 at pc
  have h00:R.total fringeFeeFn+(u.dirty:Int)≤2:=rf.fringe
  have h01:R.total primaryFringeFn+(u.dirty:Int)≤2:=rpr.fringe
  have h10:R.total tagFeeFn+(u.hot:Int)≤9:=rf.tag
  have h11:R.total primaryTagFn+(u.hot:Int)≤9:=rpr.tag
  have h20:L.total fringeFeeFn+(v.dirty:Int)≤3:=lf.fringe
  have h21:L.total primaryFringeFn+(v.dirty:Int)≤3:=lpr.fringe
  have h30:L.total tagFeeFn+(v.hot:Int)≤9:=lf.tag
  have h31:L.total primaryTagFn+(v.hot:Int)≤9:=lpr.tag
  have slope0:L.total fringeDebit1≤4+R.total fringeRefund1:=left.fringe 1
  have slope1:L.total fringeDebit2≤6+R.total fringeRefund2:=left.fringe 2
  have slope2:R.total fringeDebit4≤11+L.total fringeRefund4:=right.fringe 4
  by_cases h0:u.hot≤2
  · by_cases h1:R.total probe0≤0
    · have h:=meterCombined li ri P27SevenTenT001D9X3X2X2L0.W P27SevenTenT001D9X3X2X2L0.Z (lf.relaxBelow (bound:=P27SevenTenT001D9X3X2X2L0.capW) (by change u.dirty≤2;omega) (by change u.hot≤2;omega)) (rf.relaxBelow (bound:=P27SevenTenT001D9X3X2X2L0.capZ) (by change v.dirty≤3;omega) (by change v.hot≤9;omega)) lr rl P27SevenTenT001D9X3X2X2L0.passW P27SevenTenT001D9X3X2X2L0.passZ
      rw [P27SevenTenT001D9X3X2X2L0.sumW,P27SevenTenT001D9X3X2X2L0.sumZ] at h
      have base:P27SevenTenT001D9X3X2X2L0.W.limit l+P27SevenTenT001D9X3X2X2L0.Z.limit r+(0:Int)<0:=by decide +kernel
      omega
    · by_cases h2:R.total probe1≤0
      · have h:=meterCombined li ri P27SevenTenT001D9X3X2X2L1.W P27SevenTenT001D9X3X2X2L1.Z (lf.relaxBelow (bound:=P27SevenTenT001D9X3X2X2L1.capW) (by change u.dirty≤2;omega) (by change u.hot≤2;omega)) (rf.relaxBelow (bound:=P27SevenTenT001D9X3X2X2L1.capZ) (by change v.dirty≤3;omega) (by change v.hot≤9;omega)) lr rl P27SevenTenT001D9X3X2X2L1.passW P27SevenTenT001D9X3X2X2L1.passZ
        rw [P27SevenTenT001D9X3X2X2L1.sumW,P27SevenTenT001D9X3X2X2L1.sumZ] at h
        have base:P27SevenTenT001D9X3X2X2L1.W.limit l+P27SevenTenT001D9X3X2X2L1.Z.limit r+(-6:Int)<0:=by decide +kernel
        omega
      · have h:=meterCombined li ri P27SevenTenT001D9X3X2X2L2.W P27SevenTenT001D9X3X2X2L2.Z (lf.relaxBelow (bound:=P27SevenTenT001D9X3X2X2L2.capW) (by change u.dirty≤2;omega) (by change u.hot≤2;omega)) (rf.relaxBelow (bound:=P27SevenTenT001D9X3X2X2L2.capZ) (by change v.dirty≤3;omega) (by change v.hot≤9;omega)) lr rl P27SevenTenT001D9X3X2X2L2.passW P27SevenTenT001D9X3X2X2L2.passZ
        rw [P27SevenTenT001D9X3X2X2L2.sumW,P27SevenTenT001D9X3X2X2L2.sumZ] at h
        have base:P27SevenTenT001D9X3X2X2L2.W.limit l+P27SevenTenT001D9X3X2X2L2.Z.limit r+(-44002:Int)<0:=by decide +kernel
        omega
  · have h:=meterCombined li ri P27SevenTenT001D9X3X2X2L3.W P27SevenTenT001D9X3X2X2L3.Z (lf.relaxBelow (bound:=P27SevenTenT001D9X3X2X2L3.capW) (by change u.dirty≤2;omega) (by change u.hot≤9;omega)) (rf.relaxBelow (bound:=P27SevenTenT001D9X3X2X2L3.capZ) (by change v.dirty≤3;omega) (by change v.hot≤9;omega)) lr rl P27SevenTenT001D9X3X2X2L3.passW P27SevenTenT001D9X3X2X2L3.passZ
    rw [P27SevenTenT001D9X3X2X2L3.sumW,P27SevenTenT001D9X3X2X2L3.sumZ] at h
    have base:P27SevenTenT001D9X3X2X2L3.W.limit l+P27SevenTenT001D9X3X2X2L3.Z.limit r+(2052:Int)<0:=by decide +kernel
    omega
end Cached8101.Cross.BlockBudget.Front21.P27SevenTenT001D9X3X2X2
#print axioms Cached8101.Cross.BlockBudget.Front21.P27SevenTenT001D9X3X2X2.no
