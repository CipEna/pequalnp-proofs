import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D11X1X3X1L21
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D11X1X3X1Base
abbrev capW:Meter:=⟨3,11⟩
def WScore (a:Atom):Int:=(-60480:Int)*probe10 a+((-138780:Int)*probe11 a+((41526:Int)*mixedUseFn a+((40554:Int)*mixedFringeFn a+(0))))
theorem sumW (L:Ledger):L.total WScore=(-60480:Int)*L.total probe10+((-138780:Int)*L.total probe11+((41526:Int)*L.total mixedUseFn+((40554:Int)*L.total mixedFringeFn+(0)))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![2086074,154440,0,0,642600],![300888,50274,0,297810,46386,0,91800,59562,107460,0,2916,0,183600,119124,0,27162,0],146448⟩
def priceW (a:Atom):Int:=(![2086074,154440,0,0,642600] : Fin 5→Int) a.role - 300888*(a.n:Int) - 50274*(a.t:Int) - 297810*((if a.pure then a.v else 0):Int) - 46386*((if a.pure then a.g else 0):Int) - 91800*((a.h*a.mt):Int) - 59562*((a.h*a.mf):Int) + 107460*((en a.n a.h):Int) + 2916*((ce a.t a.g):Int) + 183600*((if a.extra then a.mt else 0):Int) + 119124*((if a.extra then a.mf else 0):Int) - 27162*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 146448*(a.owners:Int) - 13392*(a.visibleRoom l:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 13392 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 13392 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P23D11X1X3X1Data.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,11⟩
def ZScore (a:Atom):Int:=(2022882:Int)*probe12 a+((-2746464:Int)*probe13 a+((302894:Int)*fringeFeeFn a+((146448:Int)*primaryFringeFn a+((40554:Int)*mixedUseFn a+((41526:Int)*mixedFringeFn a+(0))))))
theorem sumZ (L:Ledger):L.total ZScore=(2022882:Int)*L.total probe12+((-2746464:Int)*L.total probe13+((302894:Int)*L.total fringeFeeFn+((146448:Int)*L.total primaryFringeFn+((40554:Int)*L.total mixedUseFn+((41526:Int)*L.total mixedFringeFn+(0)))))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![14752668,3891264,0,0,4178994],![1749298,414138,0,1444062,292896,55622,540168,318102,648544,477153,0,27811,0,0,0,0,0],13392⟩
def priceZ (a:Atom):Int:=(![14752668,3891264,0,0,4178994] : Fin 5→Int) a.role - 1749298*(a.n:Int) - 414138*(a.t:Int) - 1444062*((if a.pure then a.v else 0):Int) - 292896*((if a.pure then a.g else 0):Int) - 55622*((if a.pure then a.b else 0):Int) - 540168*((a.h*a.mt):Int) - 318102*((a.h*a.mf):Int) + 648544*((en a.n a.h):Int) + 477153*((a.n*a.v):Int) + 27811*((a.t*a.b):Int) + 13392*(a.owners:Int) - 146448*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 146448 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 146448 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P23D11X1X3X1Data.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23D11X1X3X1L21
