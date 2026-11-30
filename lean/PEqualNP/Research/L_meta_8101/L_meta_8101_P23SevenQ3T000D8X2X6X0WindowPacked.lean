import PEqualNP.Research.L_meta_8101.L_meta_8101_P23MaxQ3T000
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22FastScan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22MeterPrices
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22PhysicalCase
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D8X2X6X0Base
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
abbrev l:Params:=⟨9,11,7,2,0,0,0,3,4,1,⟨8,2,6,0⟩⟩
abbrev r:Params:=⟨11,9,7,3,0,0,0,4,3,2,⟨8,6,2,0⟩⟩
abbrev fringeFeeFn (a:Atom):Int:=a.fringeFee
abbrev tagFeeFn (a:Atom):Int:=a.tagFee
abbrev primaryFringeFn (a:Atom):Int:=a.primaryFringe
abbrev primaryTagFn (a:Atom):Int:=a.primaryTag
abbrev mixedUseFn (a:Atom):Int:=a.mixedUse
abbrev mixedFringeFn (a:Atom):Int:=a.mixedFringe
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D8X2X6X0Base
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D8X2X6X0WinData
open P23SevenQ3T000D8X2X6X0Base Catalogue23
theorem lOk:covers l (select l.D P23MaxQ3T000.lCodes):=
  subCover (m:=l) P23MaxQ3T000.lEq (by decide +kernel) rfl
theorem rOk:covers r (select r.D P23MaxQ3T000.rCodes):=
  subCover (m:=r) P23MaxQ3T000.rEq (by decide +kernel) rfl
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D8X2X6X0WinData
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D8X2X6X0L0
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ3T000D8X2X6X0Base
abbrev capW:Meter:=⟨6,8⟩
def WScore (a:Atom):Int:=0
theorem sumW (L:Ledger):L.total WScore=0:=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![120,0,0,0,0],![14,12,0,30,0,0,4,2,3,0,0,0,5,0,0,0,3],14⟩
def priceW (a:Atom):Int:=(![120,0,0,0,0] : Fin 5→Int) a.role - 14*(a.n:Int) - 12*(a.t:Int) - 30*((if a.pure then a.v else 0):Int) - 4*((a.h*a.mt):Int) - 2*((a.h*a.mf):Int) + 3*((en a.n a.h):Int) + 5*((if a.extra then a.mt else 0):Int) + 3*((tailCost a):Int) + 14*(a.owners:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D8X2X6X0WinData.lOk (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨2,8⟩
def ZScore (a:Atom):Int:=0
theorem sumZ (L:Ledger):L.total ZScore=0:=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![672,0,0,0,0],![0,224,0,98,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![672,0,0,0,0] : Fin 5→Int) a.role - 224*(a.t:Int) - 98*((if a.pure then a.v else 0):Int) - 14*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 14 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 14 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D8X2X6X0WinData.rOk (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D8X2X6X0L0
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D8X2X6X0
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ3T000D8X2X6X0Base
theorem no:signedCase l r:=by
  intro L R u v li ri lr rl lf rf oc pc lpr rpr
  have lc:=rf.caps;have rc:=lf.caps
  change u.dirty≤6 ∧ u.hot≤8 at lc
  change v.dirty≤2 ∧ v.hot≤8 at rc
  change L.total mixedUseFn+R.total mixedFringeFn≤0 at oc
  change R.total mixedUseFn+L.total mixedFringeFn≤0 at pc
  have h00:R.total fringeFeeFn+(u.dirty:Int)≤6:=rf.fringe
  have h01:R.total primaryFringeFn+(u.dirty:Int)≤6:=rpr.fringe
  have h10:R.total tagFeeFn+(u.hot:Int)≤8:=rf.tag
  have h11:R.total primaryTagFn+(u.hot:Int)≤8:=rpr.tag
  have h20:L.total fringeFeeFn+(v.dirty:Int)≤2:=lf.fringe
  have h21:L.total primaryFringeFn+(v.dirty:Int)≤2:=lpr.fringe
  have h30:L.total tagFeeFn+(v.hot:Int)≤8:=lf.tag
  have h31:L.total primaryTagFn+(v.hot:Int)≤8:=lpr.tag
  have h:=meterCombined li ri P23SevenQ3T000D8X2X6X0L0.W P23SevenQ3T000D8X2X6X0L0.Z (lf.relaxBelow (bound:=P23SevenQ3T000D8X2X6X0L0.capW) (by change u.dirty≤6;omega) (by change u.hot≤8;omega)) (rf.relaxBelow (bound:=P23SevenQ3T000D8X2X6X0L0.capZ) (by change v.dirty≤2;omega) (by change v.hot≤8;omega)) lr rl P23SevenQ3T000D8X2X6X0L0.passW P23SevenQ3T000D8X2X6X0L0.passZ
  rw [P23SevenQ3T000D8X2X6X0L0.sumW,P23SevenQ3T000D8X2X6X0L0.sumZ] at h
  have base:P23SevenQ3T000D8X2X6X0L0.W.limit l+P23SevenQ3T000D8X2X6X0L0.Z.limit r+(0:Int)<0:=by decide +kernel
  omega
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D8X2X6X0
#print axioms Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D8X2X6X0.no
