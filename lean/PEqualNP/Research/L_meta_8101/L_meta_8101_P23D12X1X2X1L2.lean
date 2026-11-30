import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D12X1X2X1Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D12X1X2X1Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D12X1X2X1L2
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D12X1X2X1Base
abbrev capW:Meter:=⟨2,12⟩
def WScore (a:Atom):Int:=(37440:Int)*mixedUseFn a+((80340:Int)*mixedFringeFn a+(0))
theorem sumW (L:Ledger):L.total WScore=(37440:Int)*L.total mixedUseFn+((80340:Int)*L.total mixedFringeFn+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![315900,9360,0,0,74880],![18720,18720,14040,0,16380,0,9360,0,4680,0,0,0,23400,0,0,10920,0],9360⟩
def priceW (a:Atom):Int:=(![315900,9360,0,0,74880] : Fin 5→Int) a.role - 18720*(a.n:Int) - 18720*(a.t:Int) - 14040*((if a.pure then a.h else 0):Int) - 16380*((if a.pure then a.g else 0):Int) - 9360*((a.h*a.mt):Int) + 4680*((en a.n a.h):Int) + 23400*((if a.extra then a.mt else 0):Int) - 10920*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 9360*(a.owners:Int) - 10140*(a.visibleRoom l:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 10140 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 10140 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P23D12X1X2X1Data.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,12⟩
def ZScore (a:Atom):Int:=(-89640:Int)*probe0 a+((173760:Int)*probe1 a+((70274:Int)*primaryFringeFn a+((80340:Int)*mixedUseFn a+((37440:Int)*mixedFringeFn a+(0)))))
theorem sumZ (L:Ledger):L.total ZScore=(-89640:Int)*L.total probe0+((173760:Int)*L.total probe1+((70274:Int)*L.total primaryFringeFn+((80340:Int)*L.total mixedUseFn+((37440:Int)*L.total mixedFringeFn+(0))))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![207468,66218,0,0,134082],![70274,64376,0,7326,4428,0,3042,3042,33109,0,0,0,0,0,0,0,0],10140⟩
def priceZ (a:Atom):Int:=(![207468,66218,0,0,134082] : Fin 5→Int) a.role - 70274*(a.n:Int) - 64376*(a.t:Int) - 7326*((if a.pure then a.v else 0):Int) - 4428*((if a.pure then a.g else 0):Int) - 3042*((a.h*a.mt):Int) - 3042*((a.h*a.mf):Int) + 33109*((en a.n a.h):Int) + 10140*(a.owners:Int) - 9360*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 9360 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 9360 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P23D12X1X2X1Data.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23D12X1X2X1L2
