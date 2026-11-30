import PEqualNP.Research.L_meta_8101.L_meta_8101_TC801Value
namespace Cached8101.TC801Trace
open TenProjection
set_option maxRecDepth 8000
set_option linter.unusedVariables false
theorem rules20 (D : Diagram 3) : Input20 (value D) := by
  classical
  exact {
    c2899 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 6 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
  }

end Cached8101.TC801Trace
