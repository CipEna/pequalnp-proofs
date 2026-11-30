import PEqualNP.Research.L_meta_8101.L_meta_8101_P23MaxQ2T001
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22FastScan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22MeterPrices
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22PhysicalCase
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D10X3X1X2Base
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
abbrev l:Params:=⟨9,11,7,2,0,0,1,3,4,1,⟨10,3,1,2⟩⟩
abbrev r:Params:=⟨11,9,7,2,0,0,1,4,3,2,⟨10,1,3,2⟩⟩
abbrev fringeFeeFn (a:Atom):Int:=a.fringeFee
abbrev tagFeeFn (a:Atom):Int:=a.tagFee
abbrev primaryFringeFn (a:Atom):Int:=a.primaryFringe
abbrev primaryTagFn (a:Atom):Int:=a.primaryTag
abbrev mixedUseFn (a:Atom):Int:=a.mixedUse
abbrev mixedFringeFn (a:Atom):Int:=a.mixedFringe
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D10X3X1X2Base
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D10X3X1X2WinData
open P23SevenQ2T001D10X3X1X2Base Catalogue23
theorem lOk:covers l (select l.D P23MaxQ2T001.lCodes):=
  subCover (m:=l) P23MaxQ2T001.lEq (by decide +kernel) rfl
theorem rOk:covers r (select r.D P23MaxQ2T001.rCodes):=
  subCover (m:=r) P23MaxQ2T001.rEq (by decide +kernel) rfl
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D10X3X1X2WinData
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D10X3X1X2L0
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ2T001D10X3X1X2Base
abbrev capW:Meter:=⟨1,10⟩
def WScore (a:Atom):Int:=0
theorem sumW (L:Ledger):L.total WScore=0:=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![0,0,0,0,0] : Fin 5→Int) a.role + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  simp only [priceW,WScore,add_zero];exact (by decide : ∀r:Fin 5,0≤(![0,0,0,0,0]:Fin 5→Int) r) a.role
abbrev capZ:Meter:=⟨3,10⟩
def ZScore (a:Atom):Int:=0
theorem sumZ (L:Ledger):L.total ZScore=0:=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![612,210,0,0,278],![160,14,0,108,0,0,15,20,55,0,0,0,30,45,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![612,210,0,0,278] : Fin 5→Int) a.role - 160*(a.n:Int) - 14*(a.t:Int) - 108*((if a.pure then a.v else 0):Int) - 15*((a.h*a.mt):Int) - 20*((a.h*a.mf):Int) + 55*((en a.n a.h):Int) + 30*((if a.extra then a.mt else 0):Int) + 45*((if a.extra then a.mf else 0):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ2T001D10X3X1X2WinData.rOk (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D10X3X1X2L0
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D10X3X1X2
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ2T001D10X3X1X2Base
theorem no:signedCase l r:=by
  intro L R u v li ri lr rl lf rf oc pc lpr rpr
  have lc:=rf.caps;have rc:=lf.caps
  change u.dirty≤1 ∧ u.hot≤10 at lc
  change v.dirty≤3 ∧ v.hot≤10 at rc
  change L.total mixedUseFn+R.total mixedFringeFn≤1 at oc
  change R.total mixedUseFn+L.total mixedFringeFn≤1 at pc
  have h00:R.total fringeFeeFn+(u.dirty:Int)≤1:=rf.fringe
  have h01:R.total primaryFringeFn+(u.dirty:Int)≤1:=rpr.fringe
  have h10:R.total tagFeeFn+(u.hot:Int)≤10:=rf.tag
  have h11:R.total primaryTagFn+(u.hot:Int)≤10:=rpr.tag
  have h20:L.total fringeFeeFn+(v.dirty:Int)≤3:=lf.fringe
  have h21:L.total primaryFringeFn+(v.dirty:Int)≤3:=lpr.fringe
  have h30:L.total tagFeeFn+(v.hot:Int)≤10:=lf.tag
  have h31:L.total primaryTagFn+(v.hot:Int)≤10:=lpr.tag
  have h:=meterCombined li ri P23SevenQ2T001D10X3X1X2L0.W P23SevenQ2T001D10X3X1X2L0.Z (lf.relaxBelow (bound:=P23SevenQ2T001D10X3X1X2L0.capW) (by change u.dirty≤1;omega) (by change u.hot≤10;omega)) (rf.relaxBelow (bound:=P23SevenQ2T001D10X3X1X2L0.capZ) (by change v.dirty≤3;omega) (by change v.hot≤10;omega)) lr rl P23SevenQ2T001D10X3X1X2L0.passW P23SevenQ2T001D10X3X1X2L0.passZ
  rw [P23SevenQ2T001D10X3X1X2L0.sumW,P23SevenQ2T001D10X3X1X2L0.sumZ] at h
  have base:P23SevenQ2T001D10X3X1X2L0.W.limit l+P23SevenQ2T001D10X3X1X2L0.Z.limit r+(0:Int)<0:=by decide +kernel
  omega
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D10X3X1X2
#print axioms Cached8101.Cross.BlockBudget.Front21.P23SevenQ2T001D10X3X1X2.no
