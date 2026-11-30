import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Scan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21IntegralPrices
namespace Cached8101.Cross.BlockBudget.Front21.P21Branch9X10K8P2Q3T001D12X0X3X1
set_option maxRecDepth 65000
set_option maxHeartbeats 250000000
abbrev l:Params:=⟨9,10,8,2,0,0,1,4,5,3,⟨12,0,3,1⟩⟩
abbrev r:Params:=⟨10,9,8,3,0,0,1,5,4,4,⟨12,3,0,1⟩⟩
def probe (a:Atom):Int:=if a.role=1 ∧ 1≤a.n then 1 else 0
namespace low
def W:Weigh:=⟨![6,0,0,0,6],![4,0,0,0,0,0,0,0,1,0,0,0,0,0,0,6,0],0⟩
def priceW (a:Atom):Int:=(![6,0,0,0,6] : Fin 5→Int) a.role - 4*(a.qty 0:Int) + 1*(a.qty 8:Int) - 6*(a.qty 15:Int) + (6:Int)*probe a
theorem costW (a:Atom):W.bill 0 l a+(6:Int)*probe a=priceW a:=by
  simp [Weigh.bill,priceW,W,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → 0≤W.bill 0 l a+(6:Int)*probe a:=by
  intro a loc pos;rw [costW];apply of_decide_eq_true
  exact scanAll (m:=l) (pay:=fun a=>decide (0≤priceW a)) (by decide +kernel) a loc pos
def Z:Weigh:=⟨![0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![0,0,0,0,0] : Fin 5→Int) a.role + (0:Int)*probe a
theorem costZ (a:Atom):Z.bill 0 r a+(0:Int)*probe a=priceZ a:=by
  simp [Weigh.bill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → 0≤Z.bill 0 r a+(0:Int)*probe a:=by
  intro a _ _;rw [costZ]
  have z:(![0,0,0,0,0]:Fin 5→Int)=fun _=>0:=by funext i;fin_cases i <;> rfl
  simp [priceZ,z]
end low
namespace high
def W:Weigh:=⟨![75,36,0,0,30],![20,0,3,6,0,0,3,3,8,0,0,0,6,6,0,9,0],0⟩
def priceW (a:Atom):Int:=(![75,36,0,0,30] : Fin 5→Int) a.role - 20*(a.qty 0:Int) - 3*(a.qty 2:Int) - 6*(a.qty 3:Int) - 3*(a.qty 6:Int) - 3*(a.qty 7:Int) + 8*(a.qty 8:Int) + 6*(a.qty 12:Int) + 6*(a.qty 13:Int) - 9*(a.qty 15:Int) + (-12:Int)*probe a
theorem costW (a:Atom):W.bill 0 l a+(-12:Int)*probe a=priceW a:=by
  simp [Weigh.bill,priceW,W,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → 0≤W.bill 0 l a+(-12:Int)*probe a:=by
  intro a loc pos;rw [costW];apply of_decide_eq_true
  exact scanAll (m:=l) (pay:=fun a=>decide (0≤priceW a)) (by decide +kernel) a loc pos
def Z:Weigh:=⟨![0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![0,0,0,0,0] : Fin 5→Int) a.role + (0:Int)*probe a
theorem costZ (a:Atom):Z.bill 0 r a+(0:Int)*probe a=priceZ a:=by
  simp [Weigh.bill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → 0≤Z.bill 0 r a+(0:Int)*probe a:=by
  intro a _ _;rw [costZ]
  have z:(![0,0,0,0,0]:Fin 5→Int)=fun _=>0:=by funext i;fin_cases i <;> rfl
  simp [priceZ,z]
end high
theorem no {L R} (li:Input l L) (ri:Input r R)
    (lr:L.total (fun s=>s.owners)≤R.total (fun s=>s.room r))
    (rl:R.total (fun s=>s.owners)≤L.total (fun s=>s.room l)):False:=by
  by_cases bound:L.total probe≤1
  · have no:=separatedPrices li ri low.W low.Z lr rl low.passW low.passZ
    have cut:low.W.limit l+low.Z.limit r+(6:Int)*1<0:=by decide +kernel
    omega
  · have no:=separatedPrices li ri high.W high.Z lr rl high.passW high.passZ
    have cut:high.W.limit l+high.Z.limit r+(-12:Int)*2<0:=by decide +kernel
    omega
end Cached8101.Cross.BlockBudget.Front21.P21Branch9X10K8P2Q3T001D12X0X3X1
#print axioms Cached8101.Cross.BlockBudget.Front21.P21Branch9X10K8P2Q3T001D12X0X3X1.no
