import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Scan
namespace Cached8101.Cross.BlockBudget.Front21.P21Cut9X10K8P3Q3T000D14X0X0X2
set_option maxRecDepth 65000
set_option maxHeartbeats 250000000
abbrev l:Params:=⟨9,10,8,3,0,0,0,4,5,3,⟨14,0,0,2⟩⟩
abbrev r:Params:=⟨10,9,8,3,0,0,0,5,4,4,⟨14,0,0,2⟩⟩
def W:Weigh:=⟨![576,0,0,0,0],![0,96,0,0,0,0,32,0,0,0,32,0,0,0,0,16,0],0⟩
def priceW (a:Atom):Int:=(![576,0,0,0,0] : Fin 5→Int) a.role - 96*(a.qty 1:Int) - 32*(a.qty 6:Int) + 32*(a.qty 10:Int) - 16*(a.qty 15:Int) - 48*(a.room l:Int)
theorem costW (a:Atom):W.bill 48 l a=priceW a:=by
  simp [Weigh.bill,priceW,W,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passW:Check W 48 l:=by
  apply scanSound (pay:=fun a=>decide (0≤priceW a)) (fun a ok=>by rw [costW];exact of_decide_eq_true ok)
  decide +kernel
def Z:Weigh:=⟨![144,0,0,0,0],![30,0,0,72,0,0,0,9,0,0,0,0,0,0,0,0,0],48⟩
def priceZ (a:Atom):Int:=(![144,0,0,0,0] : Fin 5→Int) a.role - 30*(a.qty 0:Int) - 72*(a.qty 3:Int) - 9*(a.qty 7:Int) + 48*(a.owners:Int)
theorem costZ (a:Atom):Z.bill 0 r a=priceZ a:=by
  simp [Weigh.bill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passZ:Check Z 0 r:=by
  apply scanSound (pay:=fun a=>decide (0≤priceZ a)) (fun a ok=>by rw [costZ];exact of_decide_eq_true ok)
  decide +kernel
theorem no {L R} (li:Input l L) (ri:Input r R)
    (lr:L.total (fun s=>s.owners)≤R.total (fun s=>s.room r))
    (rl:R.total (fun s=>s.owners)≤L.total (fun s=>s.room l)):False:=
  pairedPrices li ri W Z lr rl passW passZ (by decide +kernel)
end Cached8101.Cross.BlockBudget.Front21.P21Cut9X10K8P3Q3T000D14X0X0X2
#print axioms Cached8101.Cross.BlockBudget.Front21.P21Cut9X10K8P3Q3T000D14X0X0X2.no
