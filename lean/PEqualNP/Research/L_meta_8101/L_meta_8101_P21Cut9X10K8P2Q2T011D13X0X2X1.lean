import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Scan
namespace Cached8101.Cross.BlockBudget.Front21.P21Cut9X10K8P2Q2T011D13X0X2X1
set_option maxRecDepth 65000
set_option maxHeartbeats 250000000
abbrev l:Params:=⟨9,10,8,2,0,1,1,4,5,3,⟨13,0,2,1⟩⟩
abbrev r:Params:=⟨10,9,8,2,1,0,1,5,4,4,⟨13,2,0,1⟩⟩
def W:Weigh:=⟨![9675,900,0,0,2800],![1350,100,575,500,50,0,400,100,450,0,25,0,800,200,0,0,0],450⟩
def priceW (a:Atom):Int:=(![9675,900,0,0,2800] : Fin 5→Int) a.role - 1350*(a.qty 0:Int) - 100*(a.qty 1:Int) - 575*(a.qty 2:Int) - 500*(a.qty 3:Int) - 50*(a.qty 4:Int) - 400*(a.qty 6:Int) - 100*(a.qty 7:Int) + 450*(a.qty 8:Int) + 25*(a.qty 10:Int) + 800*(a.qty 12:Int) + 200*(a.qty 13:Int) + 450*(a.owners:Int)
theorem costW (a:Atom):W.bill 0 l a=priceW a:=by
  simp [Weigh.bill,priceW,W,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passW:Check W 0 l:=by
  apply scanSound (pay:=fun a=>decide (0≤priceW a)) (fun a ok=>by rw [costW];exact of_decide_eq_true ok)
  decide +kernel
def Z:Weigh:=⟨![26460,3744,17010,0,11970],![2028,6162,2214,2358,0,0,630,468,624,225,2211,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![26460,3744,17010,0,11970] : Fin 5→Int) a.role - 2028*(a.qty 0:Int) - 6162*(a.qty 1:Int) - 2214*(a.qty 2:Int) - 2358*(a.qty 3:Int) - 630*(a.qty 6:Int) - 468*(a.qty 7:Int) + 624*(a.qty 8:Int) + 225*(a.qty 9:Int) + 2211*(a.qty 10:Int) - 450*(a.room r:Int)
theorem costZ (a:Atom):Z.bill 450 r a=priceZ a:=by
  simp [Weigh.bill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passZ:Check Z 450 r:=by
  apply scanSound (pay:=fun a=>decide (0≤priceZ a)) (fun a ok=>by rw [costZ];exact of_decide_eq_true ok)
  decide +kernel
theorem no {L R} (li:Input l L) (ri:Input r R)
    (lr:L.total (fun s=>s.owners)≤R.total (fun s=>s.room r))
    (rl:R.total (fun s=>s.owners)≤L.total (fun s=>s.room l)):False:=
  pairedPrices li ri W Z lr rl passW passZ (by decide +kernel)
end Cached8101.Cross.BlockBudget.Front21.P21Cut9X10K8P2Q2T011D13X0X2X1
#print axioms Cached8101.Cross.BlockBudget.Front21.P21Cut9X10K8P2Q2T011D13X0X2X1.no
