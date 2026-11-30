import PEqualNP.Research.L_meta_8101.L_meta_8101_P12CleanOffers
namespace Cached8101.Cross.BlockBudget
def emptyGrid : Grid
  | 0,0 => [⟨0,0,0⟩]
  | _,_ => []
theorem emptySound (a k mode D) : GridSound emptyGrid a k mode 0 D:=by
  intro r s _ _ rs rr _
  rw [rs (by decide),rr rfl]
  exact ⟨⟨0,0,0⟩,by decide,by simp [Dominates,plus,bid,gain,zero,en,ce]⟩
end Cached8101.Cross.BlockBudget

