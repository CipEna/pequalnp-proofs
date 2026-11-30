import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD6X3X4X3CheckPart0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD6X3X4X3CheckPart1
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD6X3X4X3
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24SixTenD6X3X4X3Base
theorem no:spillCase l r:=by
  intro L R u v li ri lr rl lf rf oc pc lpr rpr left right leftSpill rightSpill
  have lc:=rf.caps;have rc:=lf.caps
  change u.dirty≤4 ∧ u.hot≤6 at lc
  change v.dirty≤3 ∧ v.hot≤6 at rc
  change L.total mixedUseFn+R.total mixedFringeFn≤0 at oc
  change R.total mixedUseFn+L.total mixedFringeFn≤0 at pc
  have h00:R.total fringeFeeFn+(u.dirty:Int)≤4:=rf.fringe
  have h01:R.total primaryFringeFn+(u.dirty:Int)≤4:=rpr.fringe
  have h10:R.total tagFeeFn+(u.hot:Int)≤6:=rf.tag
  have h11:R.total primaryTagFn+(u.hot:Int)≤6:=rpr.tag
  have h20:L.total fringeFeeFn+(v.dirty:Int)≤3:=lf.fringe
  have h21:L.total primaryFringeFn+(v.dirty:Int)≤3:=lpr.fringe
  have h30:L.total tagFeeFn+(v.hot:Int)≤6:=lf.tag
  have h31:L.total primaryTagFn+(v.hot:Int)≤6:=lpr.tag
  have slope0:R.total tagSpillFn≤6:=rightSpill (by decide)
  by_cases h0:v.dirty≤2
  · have h:=meterCombined li ri P24SixTenD6X3X4X3L0.W P24SixTenD6X3X4X3L0.Z (lf.relaxBelow (bound:=P24SixTenD6X3X4X3L0.capW) (by change u.dirty≤4;omega) (by change u.hot≤6;omega)) (rf.relaxBelow (bound:=P24SixTenD6X3X4X3L0.capZ) (by change v.dirty≤2;omega) (by change v.hot≤6;omega)) lr rl P24SixTenD6X3X4X3L0.passW P24SixTenD6X3X4X3L0.passZ
    rw [P24SixTenD6X3X4X3L0.sumW,P24SixTenD6X3X4X3L0.sumZ] at h
    have base:P24SixTenD6X3X4X3L0.W.limit l+P24SixTenD6X3X4X3L0.Z.limit r+(0:Int)<0:=by decide +kernel
    omega
  · by_cases h1:v.hot≤1
    · have h:=meterCombined li ri P24SixTenD6X3X4X3L1.W P24SixTenD6X3X4X3L1.Z (lf.relaxBelow (bound:=P24SixTenD6X3X4X3L1.capW) (by change u.dirty≤4;omega) (by change u.hot≤6;omega)) (rf.relaxBelow (bound:=P24SixTenD6X3X4X3L1.capZ) (by change v.dirty≤3;omega) (by change v.hot≤1;omega)) lr rl P24SixTenD6X3X4X3L1.passW P24SixTenD6X3X4X3L1.passZ
      rw [P24SixTenD6X3X4X3L1.sumW,P24SixTenD6X3X4X3L1.sumZ] at h
      have base:P24SixTenD6X3X4X3L1.W.limit l+P24SixTenD6X3X4X3L1.Z.limit r+(0:Int)<0:=by decide +kernel
      omega
    · by_cases h2:R.total probe0≤0
      · have h:=meterCombined li ri P24SixTenD6X3X4X3L2.W P24SixTenD6X3X4X3L2.Z (lf.relaxBelow (bound:=P24SixTenD6X3X4X3L2.capW) (by change u.dirty≤4;omega) (by change u.hot≤6;omega)) (rf.relaxBelow (bound:=P24SixTenD6X3X4X3L2.capZ) (by change v.dirty≤3;omega) (by change v.hot≤6;omega)) lr rl P24SixTenD6X3X4X3L2.passW P24SixTenD6X3X4X3L2.passZ
        rw [P24SixTenD6X3X4X3L2.sumW,P24SixTenD6X3X4X3L2.sumZ] at h
        have base:P24SixTenD6X3X4X3L2.W.limit l+P24SixTenD6X3X4X3L2.Z.limit r+(0:Int)<0:=by decide +kernel
        omega
      · by_cases h3:R.total probe1≤0
        · have h:=meterCombined li ri P24SixTenD6X3X4X3L3.W P24SixTenD6X3X4X3L3.Z (lf.relaxBelow (bound:=P24SixTenD6X3X4X3L3.capW) (by change u.dirty≤4;omega) (by change u.hot≤6;omega)) (rf.relaxBelow (bound:=P24SixTenD6X3X4X3L3.capZ) (by change v.dirty≤3;omega) (by change v.hot≤6;omega)) lr rl P24SixTenD6X3X4X3L3.passW P24SixTenD6X3X4X3L3.passZ
          rw [P24SixTenD6X3X4X3L3.sumW,P24SixTenD6X3X4X3L3.sumZ] at h
          have base:P24SixTenD6X3X4X3L3.W.limit l+P24SixTenD6X3X4X3L3.Z.limit r+(-7:Int)<0:=by decide +kernel
          omega
        · have h:=meterCombined li ri P24SixTenD6X3X4X3L4.W P24SixTenD6X3X4X3L4.Z (lf.relaxBelow (bound:=P24SixTenD6X3X4X3L4.capW) (by change u.dirty≤4;omega) (by change u.hot≤6;omega)) (rf.relaxBelow (bound:=P24SixTenD6X3X4X3L4.capZ) (by change v.dirty≤3;omega) (by change v.hot≤6;omega)) lr rl P24SixTenD6X3X4X3L4.passW P24SixTenD6X3X4X3L4.passZ
          rw [P24SixTenD6X3X4X3L4.sumW,P24SixTenD6X3X4X3L4.sumZ] at h
          have base:P24SixTenD6X3X4X3L4.W.limit l+P24SixTenD6X3X4X3L4.Z.limit r+(0:Int)<0:=by decide +kernel
          omega
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD6X3X4X3
#print axioms Cached8101.Cross.BlockBudget.Front21.P24SixTenD6X3X4X3.no
