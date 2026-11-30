import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Fast1H0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Fast1H1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Fast1H2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Fast1H3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Fast1H4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Fast1H5
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Fast1H6
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Fast1H7
namespace Cached8101.Cross.BlockBudget.Bare16
open C1
theorem cert1:run 7 4 ⟨7,4,2,2⟩ 0 4 6 3 7 7 4 5 2 0=true:=by
  rw [←fastEq poolEq mixEq _ _ _ _ _ _ _ (by decide) (by decide)]
  apply List.all_eq_true.mpr;intro n nm
  have h:∀v:Fin 8,branch v=true:=by
    intro v;fin_cases v
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
  exact h ⟨n,List.mem_range.mp nm⟩
end Cached8101.Cross.BlockBudget.Bare16
