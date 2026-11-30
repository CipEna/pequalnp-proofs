import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Scan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Prices
namespace Cached8101.Cross.BlockBudget.Front21.P22Cut9X11K9P3Q4T000D13X0X3X0
set_option maxRecDepth 65000
set_option maxHeartbeats 250000000
abbrev l:Params:=⟨9,11,9,3,0,0,0,3,4,1,⟨13,0,3,0⟩⟩
abbrev r:Params:=⟨11,9,9,4,0,0,0,4,3,2,⟨13,3,0,0⟩⟩
def W:Weigh:=⟨![1200,100,0,0,0],![320,0,0,0,0,0,60,0,140,0,0,0,60,0,0,0,0],220⟩
def priceW (a:Atom):Int:=(![1200,100,0,0,0] : Fin 5→Int) a.role - 320*(a.qty 0:Int) - 60*(a.qty 6:Int) + 140*(a.qty 8:Int) + 60*(a.qty 12:Int) + 220*(a.owners:Int)
theorem costW (a:Atom):W.visibleBill 0 l a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passW:VisibleCheck W 0 l:=by
  intro a loc pos;rw [costW];apply of_decide_eq_true
  exact scanAll (m:=l) (pay:=fun a=>decide (0≤priceW a)) (by decide +kernel) a loc pos
def Z:Weigh:=⟨![2640,0,0,0,0],![1122,0,0,660,0,0,44,143,396,0,0,297,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![2640,0,0,0,0] : Fin 5→Int) a.role - 1122*(a.qty 0:Int) - 660*(a.qty 3:Int) - 44*(a.qty 6:Int) - 143*(a.qty 7:Int) + 396*(a.qty 8:Int) + 297*(a.qty 11:Int) - 220*(a.visibleRoom r:Int)
theorem costZ (a:Atom):Z.visibleBill 220 r a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passZ:VisibleCheck Z 220 r:=by
  intro a loc pos;rw [costZ];apply of_decide_eq_true
  exact scanAll (m:=r) (pay:=fun a=>decide (0≤priceZ a)) (by decide +kernel) a loc pos
theorem no {L R} (li:Input l L) (ri:Input r R)
    (lr:L.total (fun s=>s.owners)≤R.total (fun s=>s.visibleRoom r))
    (rl:R.total (fun s=>s.owners)≤L.total (fun s=>s.visibleRoom l)):False:=
  visiblePrices li ri W Z lr rl passW passZ (by decide +kernel)
end Cached8101.Cross.BlockBudget.Front21.P22Cut9X11K9P3Q4T000D13X0X3X0
#print axioms Cached8101.Cross.BlockBudget.Front21.P22Cut9X11K9P3Q4T000D13X0X3X0.no
