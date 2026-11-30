import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Scan
namespace Cached8101.Cross.BlockBudget.Front21.P21Cut9X10K8P2Q3T001D13X0X2X1
set_option maxRecDepth 65000
set_option maxHeartbeats 250000000
abbrev l:Params:=⟨9,10,8,2,0,0,1,4,5,3,⟨13,0,2,1⟩⟩
abbrev r:Params:=⟨10,9,8,3,0,0,1,5,4,4,⟨13,2,0,1⟩⟩
def W:Weigh:=⟨![33,8,0,0,12],![6,1,3,0,0,0,1,0,2,0,0,0,2,0,0,2,0],0⟩
def priceW (a:Atom):Int:=(![33,8,0,0,12] : Fin 5→Int) a.role - 6*(a.qty 0:Int) - 1*(a.qty 1:Int) - 3*(a.qty 2:Int) - 1*(a.qty 6:Int) + 2*(a.qty 8:Int) + 2*(a.qty 12:Int) - 2*(a.qty 15:Int)
theorem costW (a:Atom):W.bill 0 l a=priceW a:=by
  simp [Weigh.bill,priceW,W,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passW:Check W 0 l:=by
  apply scanSound (pay:=fun a=>decide (0≤priceW a)) (fun a ok=>by rw [costW];exact of_decide_eq_true ok)
  decide +kernel
def Z:Weigh:=⟨![0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![0,0,0,0,0] : Fin 5→Int) a.role
theorem costZ (a:Atom):Z.bill 0 r a=priceZ a:=by
  simp [Weigh.bill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passZ:Check Z 0 r:=by
  apply scanSound (pay:=fun a=>decide (0≤priceZ a)) (fun a ok=>by rw [costZ];exact of_decide_eq_true ok)
  decide +kernel
theorem no {L R} (li:Input l L) (ri:Input r R)
    (lr:L.total (fun s=>s.owners)≤R.total (fun s=>s.room r))
    (rl:R.total (fun s=>s.owners)≤L.total (fun s=>s.room l)):False:=
  pairedPrices li ri W Z lr rl passW passZ (by decide +kernel)
end Cached8101.Cross.BlockBudget.Front21.P21Cut9X10K8P2Q3T001D13X0X2X1
#print axioms Cached8101.Cross.BlockBudget.Front21.P21Cut9X10K8P2Q3T001D13X0X2X1.no
