import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Scan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Prices
namespace Cached8101.Cross.BlockBudget.Front21.P22Cut9X11K9P3Q4T000D14X0X2X0
set_option maxRecDepth 65000
set_option maxHeartbeats 250000000
abbrev l:Params:=⟨9,11,9,3,0,0,0,3,4,1,⟨14,0,2,0⟩⟩
abbrev r:Params:=⟨11,9,9,4,0,0,0,4,3,2,⟨14,2,0,0⟩⟩
def W:Weigh:=⟨![300,0,0,0,0],![40,0,0,0,0,0,15,0,15,0,0,0,15,0,0,0,0],40⟩
def priceW (a:Atom):Int:=(![300,0,0,0,0] : Fin 5→Int) a.role - 40*(a.qty 0:Int) - 15*(a.qty 6:Int) + 15*(a.qty 8:Int) + 15*(a.qty 12:Int) + 40*(a.owners:Int)
theorem costW (a:Atom):W.visibleBill 0 l a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passW:VisibleCheck W 0 l:=by
  intro a loc pos;rw [costW];apply of_decide_eq_true
  exact scanAll (m:=l) (pay:=fun a=>decide (0≤priceW a)) (by decide +kernel) a loc pos
def Z:Weigh:=⟨![480,0,0,0,0],![188,16,0,120,0,0,8,26,72,54,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![480,0,0,0,0] : Fin 5→Int) a.role - 188*(a.qty 0:Int) - 16*(a.qty 1:Int) - 120*(a.qty 3:Int) - 8*(a.qty 6:Int) - 26*(a.qty 7:Int) + 72*(a.qty 8:Int) + 54*(a.qty 9:Int) - 40*(a.visibleRoom r:Int)
theorem costZ (a:Atom):Z.visibleBill 40 r a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passZ:VisibleCheck Z 40 r:=by
  intro a loc pos;rw [costZ];apply of_decide_eq_true
  exact scanAll (m:=r) (pay:=fun a=>decide (0≤priceZ a)) (by decide +kernel) a loc pos
theorem no {L R} (li:Input l L) (ri:Input r R)
    (lr:L.total (fun s=>s.owners)≤R.total (fun s=>s.visibleRoom r))
    (rl:R.total (fun s=>s.owners)≤L.total (fun s=>s.visibleRoom l)):False:=
  visiblePrices li ri W Z lr rl passW passZ (by decide +kernel)
end Cached8101.Cross.BlockBudget.Front21.P22Cut9X11K9P3Q4T000D14X0X2X0
#print axioms Cached8101.Cross.BlockBudget.Front21.P22Cut9X11K9P3Q4T000D14X0X2X0.no
