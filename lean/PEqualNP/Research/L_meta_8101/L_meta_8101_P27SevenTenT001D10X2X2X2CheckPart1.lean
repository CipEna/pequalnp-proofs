import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D10X2X2X2Codes
namespace Cached8101.Cross.BlockBudget.Front21.P27SevenTenT001D10X2X2X2L3
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P27SevenTenT001D10X2X2X2Base
abbrev capW:Meter:=⟨2,10⟩
def WScore (a:Atom):Int:=(3264:Int)*probe2 a+((384:Int)*primaryFringeFn a+((8640:Int)*mixedUseFn a+((12:Int)*mixedFringeFn a+((768:Int)*fringeDebit4 a+((-1656:Int)*fringeRefund2 a+(0))))))
theorem sumW (L:Ledger):L.total WScore=(3264:Int)*L.total probe2+((384:Int)*L.total primaryFringeFn+((8640:Int)*L.total mixedUseFn+((12:Int)*L.total mixedFringeFn+((768:Int)*L.total fringeDebit4+((-1656:Int)*L.total fringeRefund2+(0)))))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![18144,-3072,0,0,4032],![960,3264,0,2292,0,0,576,576,288,0,0,0,864,576,0,0,0],960⟩
def priceW (a:Atom):Int:=(![18144,-3072,0,0,4032] : Fin 5→Int) a.role - 960*(a.n:Int) - 3264*(a.t:Int) - 2292*((if a.pure then a.v else 0):Int) - 576*((a.h*a.mt):Int) - 576*((a.h*a.mf):Int) + 288*((en a.n a.h):Int) + 864*((if a.extra then a.mt else 0):Int) + 576*((if a.extra then a.mf else 0):Int) + 960*(a.owners:Int) - 12*(a.visibleRoom l:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 12 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 12 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P27SevenTenT001D10X2X2X2Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨2,10⟩
def ZScore (a:Atom):Int:=(-35418:Int)*probe0 a+((15982:Int)*probe3 a+((12:Int)*mixedUseFn a+((8640:Int)*mixedFringeFn a+((-768:Int)*fringeRefund4 a+((1656:Int)*fringeDebit2 a+(0))))))
theorem sumZ (L:Ledger):L.total ZScore=(-35418:Int)*L.total probe0+((15982:Int)*L.total probe3+((12:Int)*L.total mixedUseFn+((8640:Int)*L.total mixedFringeFn+((-768:Int)*L.total fringeRefund4+((1656:Int)*L.total fringeDebit2+(0)))))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![146901,14320,0,0,26096],![13242,911,0,14350,8640,5135,3315,3312,4414,0,0,0,7732,6624,0,0,0],12⟩
def priceZ (a:Atom):Int:=(![146901,14320,0,0,26096] : Fin 5→Int) a.role - 13242*(a.n:Int) - 911*(a.t:Int) - 14350*((if a.pure then a.v else 0):Int) - 8640*((if a.pure then a.g else 0):Int) - 5135*((if a.pure then a.b else 0):Int) - 3315*((a.h*a.mt):Int) - 3312*((a.h*a.mf):Int) + 4414*((en a.n a.h):Int) + 7732*((if a.extra then a.mt else 0):Int) + 6624*((if a.extra then a.mf else 0):Int) + 12*(a.owners:Int) - 960*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 960 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 960 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P27SevenTenT001D10X2X2X2Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P27SevenTenT001D10X2X2X2L3
namespace Cached8101.Cross.BlockBudget.Front21.P27SevenTenT001D10X2X2X2L4
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P27SevenTenT001D10X2X2X2Base
abbrev capW:Meter:=⟨2,10⟩
def WScore (a:Atom):Int:=(418:Int)*probe2 a+((421:Int)*probe4 a+((24:Int)*primaryFringeFn a+((1170:Int)*mixedUseFn a+((48:Int)*fringeDebit2 a+((18:Int)*fringeDebit4 a+(0))))))
theorem sumW (L:Ledger):L.total WScore=(418:Int)*L.total probe2+((421:Int)*L.total probe4+((24:Int)*L.total primaryFringeFn+((1170:Int)*L.total mixedUseFn+((48:Int)*L.total fringeDebit2+((18:Int)*L.total fringeDebit4+(0)))))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![1270,-168,0,0,294],![66,424,0,168,3,0,42,42,21,0,3,0,63,42,0,0,0],66⟩
def priceW (a:Atom):Int:=(![1270,-168,0,0,294] : Fin 5→Int) a.role - 66*(a.n:Int) - 424*(a.t:Int) - 168*((if a.pure then a.v else 0):Int) - 3*((if a.pure then a.g else 0):Int) - 42*((a.h*a.mt):Int) - 42*((a.h*a.mf):Int) + 21*((en a.n a.h):Int) + 3*((ce a.t a.g):Int) + 63*((if a.extra then a.mt else 0):Int) + 42*((if a.extra then a.mf else 0):Int) + 66*(a.owners:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P27SevenTenT001D10X2X2X2Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨2,10⟩
def ZScore (a:Atom):Int:=(-3258:Int)*probe0 a+((-1170:Int)*probe3 a+((1170:Int)*mixedFringeFn a+((-48:Int)*fringeRefund2 a+((-18:Int)*fringeRefund4 a+(0)))))
theorem sumZ (L:Ledger):L.total ZScore=(-3258:Int)*L.total probe0+((-1170:Int)*L.total probe3+((1170:Int)*L.total mixedFringeFn+((-48:Int)*L.total fringeRefund2+((-18:Int)*L.total fringeRefund4+(0))))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![6804,1170,0,0,1170],![780,0,585,0,207,0,0,0,195,0,0,0,0,0,0,186,0],0⟩
def priceZ (a:Atom):Int:=(![6804,1170,0,0,1170] : Fin 5→Int) a.role - 780*(a.n:Int) - 585*((if a.pure then a.h else 0):Int) - 207*((if a.pure then a.g else 0):Int) + 195*((en a.n a.h):Int) - 186*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) - 66*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 66 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 66 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P27SevenTenT001D10X2X2X2Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P27SevenTenT001D10X2X2X2L4
namespace Cached8101.Cross.BlockBudget.Front21.P27SevenTenT001D10X2X2X2L5
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P27SevenTenT001D10X2X2X2Base
abbrev capW:Meter:=⟨2,10⟩
def WScore (a:Atom):Int:=(262:Int)*probe2 a+((-5164:Int)*probe4 a+((786:Int)*mixedUseFn a+((3240:Int)*mixedFringeFn a+((-72:Int)*fringeRefund2 a+(0)))))
theorem sumW (L:Ledger):L.total WScore=(262:Int)*L.total probe2+((-5164:Int)*L.total probe4+((786:Int)*L.total mixedUseFn+((3240:Int)*L.total mixedFringeFn+((-72:Int)*L.total fringeRefund2+(0))))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![8928,0,0,0,0],![0,262,0,0,1080,0,0,0,0,0,0,0,0,0,0,420,0],0⟩
def priceW (a:Atom):Int:=(![8928,0,0,0,0] : Fin 5→Int) a.role - 262*(a.t:Int) - 1080*((if a.pure then a.g else 0):Int) - 420*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) - 120*(a.visibleRoom l:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 120 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 120 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P27SevenTenT001D10X2X2X2Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨2,10⟩
def ZScore (a:Atom):Int:=(-3930:Int)*probe0 a+((-4098:Int)*probe3 a+((3240:Int)*mixedUseFn a+((786:Int)*mixedFringeFn a+((72:Int)*fringeDebit2 a+(0)))))
theorem sumZ (L:Ledger):L.total ZScore=(-3930:Int)*L.total probe0+((-4098:Int)*L.total probe3+((3240:Int)*L.total mixedUseFn+((786:Int)*L.total mixedFringeFn+((72:Int)*L.total fringeDebit2+(0))))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![16440,3498,0,0,3978],![3144,1620,987,240,585,786,24,48,1203,0,0,0,48,96,0,786,0],120⟩
def priceZ (a:Atom):Int:=(![16440,3498,0,0,3978] : Fin 5→Int) a.role - 3144*(a.n:Int) - 1620*(a.t:Int) - 987*((if a.pure then a.h else 0):Int) - 240*((if a.pure then a.v else 0):Int) - 585*((if a.pure then a.g else 0):Int) - 786*((if a.pure then a.b else 0):Int) - 24*((a.h*a.mt):Int) - 48*((a.h*a.mf):Int) + 1203*((en a.n a.h):Int) + 48*((if a.extra then a.mt else 0):Int) + 96*((if a.extra then a.mf else 0):Int) - 786*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 120*(a.owners:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P27SevenTenT001D10X2X2X2Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P27SevenTenT001D10X2X2X2L5
