import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Front21
def legalGrid (ls:List (Nat×Nat×Nat)) (k lp lq:Nat) (sorted:Bool):Bool:=
  (List.range (k+1)).all fun p=>(List.range (k+1)).all fun q=>
    decide (¬(lp≤p ∧ lq≤q ∧ p+q+2≤k ∧ (sorted=true → p≤q)) ∨ (p,q,k-(p+q+2))∈ls)
theorem ofGrid {ls k lp lq p q m sorted} (checked:legalGrid ls k lp lq sorted=true) (hp:lp≤p) (hq:lq≤q)
    (s:p+q+m+2=k) (ord:sorted=true → p≤q):(p,q,m)∈ls:=by
  have one:=List.all_eq_true.mp checked p (List.mem_range.mpr (by omega))
  have two:=of_decide_eq_true (List.all_eq_true.mp one q (List.mem_range.mpr (by omega)))
  have yes:=two.resolve_left (not_not_intro ⟨hp,hq,by omega,ord⟩)
  rwa [show k-(p+q+2)=m by omega] at yes
end Cached8101.Cross.BlockBudget.Front21
