import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Scan
namespace Cached8101.Cross.BlockBudget.Front21.P21Cut9X10K7P1Q2T101D11X1X3X1
set_option maxRecDepth 65000
set_option maxHeartbeats 250000000
abbrev l:Params:=⟨9,10,7,1,1,0,1,4,5,3,⟨11,1,3,1⟩⟩
abbrev r:Params:=⟨10,9,7,2,0,1,1,5,4,4,⟨11,3,1,1⟩⟩
def W:Weigh:=⟨![-40525,0,70875,0,9000],![5875,0,0,0,0,0,6000,2625,1500,0,0,0,16625,10500,5875,0,0],0⟩
def priceW (a:Atom):Int:=(![-40525,0,70875,0,9000] : Fin 5→Int) a.role - 5875*(a.qty 0:Int) - 6000*(a.qty 6:Int) - 2625*(a.qty 7:Int) + 1500*(a.qty 8:Int) + 16625*(a.qty 12:Int) + 10500*(a.qty 13:Int) + 5875*(a.qty 14:Int) - 300*(a.room l:Int)
theorem costW (a:Atom):W.bill 300 l a=priceW a:=by
  simp [Weigh.bill,priceW,W,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passW:Check W 300 l:=by
  apply scanSound (pay:=fun a=>decide (0≤priceW a)) (fun a ok=>by rw [costW];exact of_decide_eq_true ok)
  decide +kernel
def Z:Weigh:=⟨![3975,0,0,0,1008],![300,104,0,576,27,0,168,144,100,0,27,0,168,256,0,0,0],300⟩
def priceZ (a:Atom):Int:=(![3975,0,0,0,1008] : Fin 5→Int) a.role - 300*(a.qty 0:Int) - 104*(a.qty 1:Int) - 576*(a.qty 3:Int) - 27*(a.qty 4:Int) - 168*(a.qty 6:Int) - 144*(a.qty 7:Int) + 100*(a.qty 8:Int) + 27*(a.qty 10:Int) + 168*(a.qty 12:Int) + 256*(a.qty 13:Int) + 300*(a.owners:Int)
theorem costZ (a:Atom):Z.bill 0 r a=priceZ a:=by
  simp [Weigh.bill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passZ:Check Z 0 r:=by
  apply scanSound (pay:=fun a=>decide (0≤priceZ a)) (fun a ok=>by rw [costZ];exact of_decide_eq_true ok)
  decide +kernel
theorem no {L R} (li:Input l L) (ri:Input r R)
    (lr:L.total (fun s=>s.owners)≤R.total (fun s=>s.room r))
    (rl:R.total (fun s=>s.owners)≤L.total (fun s=>s.room l)):False:=
  pairedPrices li ri W Z lr rl passW passZ (by decide +kernel)
end Cached8101.Cross.BlockBudget.Front21.P21Cut9X10K7P1Q2T101D11X1X3X1
#print axioms Cached8101.Cross.BlockBudget.Front21.P21Cut9X10K7P1Q2T101D11X1X3X1.no
