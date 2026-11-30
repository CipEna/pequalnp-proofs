import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Scan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Prices
namespace Cached8101.Cross.BlockBudget.Front21.P22Cut9X11K6P2Q2T000D5X4X3X4
set_option maxRecDepth 65000
set_option maxHeartbeats 250000000
abbrev l:Params:=⟨9,11,6,2,0,0,0,3,4,1,⟨5,4,3,4⟩⟩
abbrev r:Params:=⟨11,9,6,2,0,0,0,4,3,2,⟨5,3,4,4⟩⟩
def W:Weigh:=⟨![0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![0,0,0,0,0] : Fin 5→Int) a.role
theorem costW (a:Atom):W.visibleBill 0 l a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passW:VisibleCheck W 0 l:=by
  intro a loc pos;rw [costW];apply of_decide_eq_true
  exact scanAll (m:=l) (pay:=fun a=>decide (0≤priceW a)) (by decide +kernel) a loc pos
def Z:Weigh:=⟨![44,18,0,0,0],![16,1,1,0,0,0,2,1,10,0,0,0,1,0,0,4,3],0⟩
def priceZ (a:Atom):Int:=(![44,18,0,0,0] : Fin 5→Int) a.role - 16*(a.qty 0:Int) - 1*(a.qty 1:Int) - 1*(a.qty 2:Int) - 2*(a.qty 6:Int) - 1*(a.qty 7:Int) + 10*(a.qty 8:Int) + 1*(a.qty 12:Int) - 4*(a.qty 15:Int) + 3*(a.qty 16:Int)
theorem costZ (a:Atom):Z.visibleBill 0 r a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passZ:VisibleCheck Z 0 r:=by
  intro a loc pos;rw [costZ];apply of_decide_eq_true
  exact scanAll (m:=r) (pay:=fun a=>decide (0≤priceZ a)) (by decide +kernel) a loc pos
theorem no {L R} (li:Input l L) (ri:Input r R)
    (lr:L.total (fun s=>s.owners)≤R.total (fun s=>s.visibleRoom r))
    (rl:R.total (fun s=>s.owners)≤L.total (fun s=>s.visibleRoom l)):False:=
  visiblePrices li ri W Z lr rl passW passZ (by decide +kernel)
end Cached8101.Cross.BlockBudget.Front21.P22Cut9X11K6P2Q2T000D5X4X3X4
#print axioms Cached8101.Cross.BlockBudget.Front21.P22Cut9X11K6P2Q2T000D5X4X3X4.no
