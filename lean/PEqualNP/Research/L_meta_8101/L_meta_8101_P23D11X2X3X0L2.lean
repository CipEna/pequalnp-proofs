import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X2X3X0Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X2X3X0Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D11X2X3X0L2
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D11X2X3X0Base
abbrev capW:Meter:=⟨3,11⟩
def WScore (a:Atom):Int:=(-183600:Int)*probe0 a+((30600:Int)*mixedUseFn a+((1530:Int)*mixedFringeFn a+(0)))
theorem sumW (L:Ledger):L.total WScore=(-183600:Int)*L.total probe0+((30600:Int)*L.total mixedUseFn+((1530:Int)*L.total mixedFringeFn+(0))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![2456910,498784,0,0,980568],![421320,195012,68616,729180,63198,0,57780,57780,168528,0,0,100215,115560,0,0,0,4236],3400⟩
def priceW (a:Atom):Int:=(![2456910,498784,0,0,980568] : Fin 5→Int) a.role - 421320*(a.n:Int) - 195012*(a.t:Int) - 68616*((if a.pure then a.h else 0):Int) - 729180*((if a.pure then a.v else 0):Int) - 63198*((if a.pure then a.g else 0):Int) - 57780*((a.h*a.mt):Int) - 57780*((a.h*a.mf):Int) + 168528*((en a.n a.h):Int) + 100215*((a.t*a.b):Int) + 115560*((if a.extra then a.mt else 0):Int) + 4236*((tailCost a):Int) + 3400*(a.owners:Int) - 18360*(a.visibleRoom l:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 18360 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 18360 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P23D11X2X3X0Data.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨2,11⟩
def ZScore (a:Atom):Int:=(-53550:Int)*probe1 a+((1530:Int)*mixedUseFn a+((30600:Int)*mixedFringeFn a+(0)))
theorem sumZ (L:Ledger):L.total ZScore=(-53550:Int)*L.total probe1+((1530:Int)*L.total mixedUseFn+((30600:Int)*L.total mixedFringeFn+(0))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![193545,15300,0,0,44370],![24990,765,0,37995,0,0,4335,4845,7650,0,0,18105,0,0,0,0,0],18360⟩
def priceZ (a:Atom):Int:=(![193545,15300,0,0,44370] : Fin 5→Int) a.role - 24990*(a.n:Int) - 765*(a.t:Int) - 37995*((if a.pure then a.v else 0):Int) - 4335*((a.h*a.mt):Int) - 4845*((a.h*a.mf):Int) + 7650*((en a.n a.h):Int) + 18105*((a.t*a.b):Int) + 18360*(a.owners:Int) - 3400*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 3400 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 3400 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P23D11X2X3X0Data.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23D11X2X3X0L2
