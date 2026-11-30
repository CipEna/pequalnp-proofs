import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D7X2X5X2WinData
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D7X2X5X2L3
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ3T000D7X2X5X2Base
abbrev capW:Meter:=⟨5,1⟩
def WScore (a:Atom):Int:=(-819:Int)*probe1 a+((-1512:Int)*probe2 a+((210:Int)*fringeDebit1 a+((63:Int)*fringeDebit2 a+(0))))
theorem sumW (L:Ledger):L.total WScore=(-819:Int)*L.total probe1+((-1512:Int)*L.total probe2+((210:Int)*L.total fringeDebit1+((63:Int)*L.total fringeDebit2+(0)))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![5985,-336,0,0,0],![588,399,0,1050,0,0,189,210,84,0,0,0,147,168,0,0,336],630⟩
def priceW (a:Atom):Int:=(![5985,-336,0,0,0] : Fin 5→Int) a.role - 588*(a.n:Int) - 399*(a.t:Int) - 1050*((if a.pure then a.v else 0):Int) - 189*((a.h*a.mt):Int) - 210*((a.h*a.mf):Int) + 84*((en a.n a.h):Int) + 147*((if a.extra then a.mt else 0):Int) + 168*((if a.extra then a.mf else 0):Int) + 336*((tailCost a):Int) + 630*(a.owners:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D7X2X5X2WinData.lOk (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨2,1⟩
def ZScore (a:Atom):Int:=(9658:Int)*probe0 a+((240:Int)*primaryFringeFn a+((-210:Int)*fringeRefund1 a+((-63:Int)*fringeRefund2 a+(0))))
theorem sumZ (L:Ledger):L.total ZScore=(9658:Int)*L.total probe0+((240:Int)*L.total primaryFringeFn+((-210:Int)*L.total fringeRefund1+((-63:Int)*L.total fringeRefund2+(0)))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![47126,900,0,0,0],![660,14968,0,0,7560,0,0,90,210,0,0,0,0,180,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![47126,900,0,0,0] : Fin 5→Int) a.role - 660*(a.n:Int) - 14968*(a.t:Int) - 7560*((if a.pure then a.g else 0):Int) - 90*((a.h*a.mf):Int) + 210*((en a.n a.h):Int) + 180*((if a.extra then a.mf else 0):Int) - 630*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 630 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 630 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D7X2X5X2WinData.rOk (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D7X2X5X2L3
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D7X2X5X2L4
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ3T000D7X2X5X2Base
abbrev capW:Meter:=⟨5,1⟩
def WScore (a:Atom):Int:=(200:Int)*primaryTagFn a+((120:Int)*fringeDebit2 a+((12:Int)*fringeDebit4 a+(0)))
theorem sumW (L:Ledger):L.total WScore=(200:Int)*L.total primaryTagFn+((120:Int)*L.total fringeDebit2+((12:Int)*L.total fringeDebit4+(0))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![1800,192,0,0,0],![480,120,0,285,90,0,60,60,100,0,0,0,60,60,0,15,0],0⟩
def priceW (a:Atom):Int:=(![1800,192,0,0,0] : Fin 5→Int) a.role - 480*(a.n:Int) - 120*(a.t:Int) - 285*((if a.pure then a.v else 0):Int) - 90*((if a.pure then a.g else 0):Int) - 60*((a.h*a.mt):Int) - 60*((a.h*a.mf):Int) + 100*((en a.n a.h):Int) + 60*((if a.extra then a.mt else 0):Int) + 60*((if a.extra then a.mf else 0):Int) - 15*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D7X2X5X2WinData.lOk (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨2,7⟩
def ZScore (a:Atom):Int:=(540:Int)*probe0 a+((12:Int)*fringeFeeFn a+((-120:Int)*fringeRefund2 a+((-12:Int)*fringeRefund4 a+(0))))
theorem sumZ (L:Ledger):L.total ZScore=(540:Int)*L.total probe0+((12:Int)*L.total fringeFeeFn+((-120:Int)*L.total fringeRefund2+((-12:Int)*L.total fringeRefund4+(0)))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![1152,0,0,0,0],![0,564,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![1152,0,0,0,0] : Fin 5→Int) a.role - 564*(a.t:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D7X2X5X2WinData.rOk (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D7X2X5X2L4
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D7X2X5X2L5
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ3T000D7X2X5X2Base
abbrev capW:Meter:=⟨5,1⟩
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
abbrev capZ:Meter:=⟨2,7⟩
def ZScore (a:Atom):Int:=(-2:Int)*probe0 a+(0)
theorem sumZ (L:Ledger):L.total ZScore=(-2:Int)*L.total probe0+(0):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![2,2,0,0,0],![2,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![2,2,0,0,0] : Fin 5→Int) a.role - 2*(a.n:Int) + 1*((en a.n a.h):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D7X2X5X2WinData.rOk (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D7X2X5X2L5
