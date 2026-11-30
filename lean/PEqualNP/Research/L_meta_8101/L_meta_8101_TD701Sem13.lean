import PEqualNP.Research.L_meta_8101.L_meta_8101_TD701Value
namespace Cached8101.TD701Trace
open SevenTenProjection
set_option maxRecDepth 8000
set_option linter.unusedVariables false
theorem rules26 (D : Diagram 4) : Input26 (value D) := by
  classical
  exact {
    c3045 := cutNNP (fun h0 h1 h2 => h2 (h0.2 2 (by decide) h1))
    c3046 := cutNNP (fun h0 h1 h2 => h2 (h0.2 3 (by decide) h1))
    c3047 := cutNNP (fun h0 h1 h2 => h2 (h0.2 4 (by decide) h1))
    c3048 := cutNNP (fun h0 h1 h2 => h2 (h0.2 5 (by decide) h1))
    c3050 := cutNP (fun h0 h1 => h1 h0.1)
    c3051 := cutNNP (fun h0 h1 h2 => h2 (h0.2 0 (by decide) h1))
    c3052 := cutNNP (fun h0 h1 h2 => h2 (h0.2 1 (by decide) h1))
    c3053 := cutNNP (fun h0 h1 h2 => h2 (h0.2 2 (by decide) h1))
    c3054 := cutNNP (fun h0 h1 h2 => h2 (h0.2 3 (by decide) h1))
    c3055 := cutNNP (fun h0 h1 h2 => h2 (h0.2 4 (by decide) h1))
    c3056 := cutNNP (fun h0 h1 h2 => h2 (h0.2 5 (by decide) h1))
    c3058 := chooseRow D 6 (by decide)
  }

end Cached8101.TD701Trace
