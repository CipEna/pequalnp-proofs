import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Accelerated
namespace Cached8101.Cross.BlockBudget.Owners20.Seven
open SqCert17 (Pr)
set_option maxHeartbeats 800000
def rowsOK (D:Caps) (P M:List Pr) (ks:List Key):Bool:=
 P.all fun r=>P.all fun s=>if pairPass D r s then
   M.all fun m=>if pre D r s m ∧ coarse D r s m then
     (List.range 3).all fun v=>(List.range 8).all fun H=>
       if accepts D r s m v H then ks.any fun q=>decide (shape q r s m v H) else true
     else true
  else true
theorem rowsSound {D P M ks} (lim:D.z≤16) (yes:rowsOK D P M ks=true):primaryTest D P M ks:=by
  apply fastSound lim
  intro r rm s sm pass m mm preOK keep vm H acc
  have b:=List.all_eq_true.mp (List.all_eq_true.mp yes _ rm) _ sm
  rw [if_pos pass] at b
  have c:=List.all_eq_true.mp b _ mm;rw [if_pos (And.intro preOK keep)] at c
  have d:=List.all_eq_true.mp (List.all_eq_true.mp c _ (List.mem_range.mpr vm.isLt)) _ (List.mem_range.mpr H.isLt)
  rw [if_pos acc] at d
  obtain ⟨q,qm,ok⟩:=List.any_eq_true.mp d
  exact ⟨q,qm,of_decide_eq_true ok⟩
end Cached8101.Cross.BlockBudget.Owners20.Seven
#print axioms Cached8101.Cross.BlockBudget.Owners20.Seven.rowsSound
