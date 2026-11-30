import PEqualNP.Research.L_meta_8101.L_meta_8101_P28ExistingSquareK6P2Q2T000D4X6X5X1CheckPart0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P28ExistingSquareK6P2Q2T000D4X6X5X1CheckPart1
namespace Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X6X5X1
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P28ExistingSquareK6P2Q2T000D4X6X5X1Base
theorem no:discountCase l r:=by
  intro L R u v li ri lr rl lf rf oc pc lpr rpr left right
  have lc:=rf.caps;have rc:=lf.caps
  change u.dirty≤5 ∧ u.hot≤4 at lc
  change v.dirty≤6 ∧ v.hot≤4 at rc
  change L.total mixedUseFn+R.total mixedFringeFn≤0 at oc
  change R.total mixedUseFn+L.total mixedFringeFn≤0 at pc
  have h00:R.total fringeFeeFn+(u.dirty:Int)≤5:=rf.fringe
  have h01:R.total primaryFringeFn+(u.dirty:Int)≤5:=rpr.fringe
  have h10:R.total tagFeeFn+(u.hot:Int)≤4:=rf.tag
  have h11:R.total primaryTagFn+(u.hot:Int)≤4:=rpr.tag
  have h20:L.total fringeFeeFn+(v.dirty:Int)≤6:=lf.fringe
  have h21:L.total primaryFringeFn+(v.dirty:Int)≤6:=lpr.fringe
  have h30:L.total tagFeeFn+(v.hot:Int)≤4:=lf.tag
  have h31:L.total primaryTagFn+(v.hot:Int)≤4:=lpr.tag
  have slope0:L.total fringeDebit1≤6+R.total fringeRefund1:=left.fringe 1
  have slope1:L.total fringeDebit4≤9+R.total fringeRefund4:=left.fringe 4
  have slope2:R.total fringeDebit1≤7+L.total fringeRefund1:=right.fringe 1
  have slope3:R.total fringeDebit4≤10+L.total fringeRefund4:=right.fringe 4
  have slope4:R.total tagDebit4≤24+L.total tagRefund4:=right.tag 4
  by_cases h0:v.hot≤1
  · by_cases h1:u.hot≤0
    · by_cases h2:R.total probe0≤1
      · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D4X6X5X1L0.W P28ExistingSquareK6P2Q2T000D4X6X5X1L0.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D4X6X5X1L0.capW) (by change u.dirty≤5;omega) (by change u.hot≤0;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D4X6X5X1L0.capZ) (by change v.dirty≤6;omega) (by change v.hot≤1;omega)) lr rl P28ExistingSquareK6P2Q2T000D4X6X5X1L0.passW P28ExistingSquareK6P2Q2T000D4X6X5X1L0.passZ
        rw [P28ExistingSquareK6P2Q2T000D4X6X5X1L0.sumW,P28ExistingSquareK6P2Q2T000D4X6X5X1L0.sumZ] at h
        have base:P28ExistingSquareK6P2Q2T000D4X6X5X1L0.W.limit l+P28ExistingSquareK6P2Q2T000D4X6X5X1L0.Z.limit r+(46:Int)<0:=by decide +kernel
        omega
      · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D4X6X5X1L1.W P28ExistingSquareK6P2Q2T000D4X6X5X1L1.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D4X6X5X1L1.capW) (by change u.dirty≤5;omega) (by change u.hot≤0;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D4X6X5X1L1.capZ) (by change v.dirty≤6;omega) (by change v.hot≤1;omega)) lr rl P28ExistingSquareK6P2Q2T000D4X6X5X1L1.passW P28ExistingSquareK6P2Q2T000D4X6X5X1L1.passZ
        rw [P28ExistingSquareK6P2Q2T000D4X6X5X1L1.sumW,P28ExistingSquareK6P2Q2T000D4X6X5X1L1.sumZ] at h
        have base:P28ExistingSquareK6P2Q2T000D4X6X5X1L1.W.limit l+P28ExistingSquareK6P2Q2T000D4X6X5X1L1.Z.limit r+(766:Int)<0:=by decide +kernel
        omega
    · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D4X6X5X1L2.W P28ExistingSquareK6P2Q2T000D4X6X5X1L2.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D4X6X5X1L2.capW) (by change u.dirty≤5;omega) (by change u.hot≤4;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D4X6X5X1L2.capZ) (by change v.dirty≤6;omega) (by change v.hot≤1;omega)) lr rl P28ExistingSquareK6P2Q2T000D4X6X5X1L2.passW P28ExistingSquareK6P2Q2T000D4X6X5X1L2.passZ
      rw [P28ExistingSquareK6P2Q2T000D4X6X5X1L2.sumW,P28ExistingSquareK6P2Q2T000D4X6X5X1L2.sumZ] at h
      have base:P28ExistingSquareK6P2Q2T000D4X6X5X1L2.W.limit l+P28ExistingSquareK6P2Q2T000D4X6X5X1L2.Z.limit r+(27:Int)<0:=by decide +kernel
      omega
  · have h:=meterCombined li ri P28ExistingSquareK6P2Q2T000D4X6X5X1L3.W P28ExistingSquareK6P2Q2T000D4X6X5X1L3.Z (lf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D4X6X5X1L3.capW) (by change u.dirty≤5;omega) (by change u.hot≤4;omega)) (rf.relaxBelow (bound:=P28ExistingSquareK6P2Q2T000D4X6X5X1L3.capZ) (by change v.dirty≤6;omega) (by change v.hot≤4;omega)) lr rl P28ExistingSquareK6P2Q2T000D4X6X5X1L3.passW P28ExistingSquareK6P2Q2T000D4X6X5X1L3.passZ
    rw [P28ExistingSquareK6P2Q2T000D4X6X5X1L3.sumW,P28ExistingSquareK6P2Q2T000D4X6X5X1L3.sumZ] at h
    have base:P28ExistingSquareK6P2Q2T000D4X6X5X1L3.W.limit l+P28ExistingSquareK6P2Q2T000D4X6X5X1L3.Z.limit r+(18:Int)<0:=by decide +kernel
    omega
end Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X6X5X1
#print axioms Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X6X5X1.no
