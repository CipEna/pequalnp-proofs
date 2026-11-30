import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Scan
namespace Cached8101.Cross.BlockBudget.Front21.P21Cut9X11K9P3Q4T000D12X0X4X0
set_option maxRecDepth 65000
set_option maxHeartbeats 250000000
abbrev l:Params:=⟨9,11,9,3,0,0,0,3,4,1,⟨12,0,4,0⟩⟩
abbrev r:Params:=⟨11,9,9,4,0,0,0,4,3,2,⟨12,4,0,0⟩⟩
def W:Weigh:=⟨![300,40,0,0,0],![80,0,0,0,0,0,15,0,35,0,0,0,15,0,0,0,15],40⟩
def priceW (a:Atom):Int:=(![300,40,0,0,0] : Fin 5→Int) a.role - 80*(a.qty 0:Int) - 15*(a.qty 6:Int) + 35*(a.qty 8:Int) + 15*(a.qty 12:Int) + 15*(a.qty 16:Int) + 40*(a.owners:Int)
theorem costW (a:Atom):W.bill 0 l a=priceW a:=by
  simp [Weigh.bill,priceW,W,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passW:Check W 0 l:=by
  apply scanSound (pay:=fun a=>decide (0≤priceW a)) (fun a ok=>by rw [costW];exact of_decide_eq_true ok)
  decide +kernel
def Z:Weigh:=⟨![720,0,0,0,0],![12,196,0,0,0,0,32,8,0,12,88,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![720,0,0,0,0] : Fin 5→Int) a.role - 12*(a.qty 0:Int) - 196*(a.qty 1:Int) - 32*(a.qty 6:Int) - 8*(a.qty 7:Int) + 12*(a.qty 9:Int) + 88*(a.qty 10:Int) - 40*(a.room r:Int)
theorem costZ (a:Atom):Z.bill 40 r a=priceZ a:=by
  simp [Weigh.bill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passZ:Check Z 40 r:=by
  apply scanSound (pay:=fun a=>decide (0≤priceZ a)) (fun a ok=>by rw [costZ];exact of_decide_eq_true ok)
  decide +kernel
theorem no {L R} (li:Input l L) (ri:Input r R)
    (lr:L.total (fun s=>s.owners)≤R.total (fun s=>s.room r))
    (rl:R.total (fun s=>s.owners)≤L.total (fun s=>s.room l)):False:=
  pairedPrices li ri W Z lr rl passW passZ (by decide +kernel)
end Cached8101.Cross.BlockBudget.Front21.P21Cut9X11K9P3Q4T000D12X0X4X0
#print axioms Cached8101.Cross.BlockBudget.Front21.P21Cut9X11K9P3Q4T000D12X0X4X0.no
