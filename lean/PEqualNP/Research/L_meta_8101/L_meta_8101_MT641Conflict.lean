import PEqualNP.Research.L_meta_8101.L_meta_8101_MT641AllInputs
import PEqualNP.Research.L_meta_8101.L_meta_8101_MT641TraceBlock08
namespace Cached8101.MT641Trace
open CorePair
set_option linter.unusedVariables false
set_option maxRecDepth 8000
theorem impossible (K : Candidate) {f : V → OperandId 20}  (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (sk : (paired f).card=6) {c} (aa : (SixCore.core K.A K.B c).card = 10) (bb : (SixCore.core K.A K.B (!c)).card = 7) : False := by
  have size (d) : (SixCore.core K.A K.B (shore c d)).card = (⟨6,4,1⟩ : Shape).n d := by cases d <;> first | exact aa | exact bb
  obtain ⟨I⟩ := indexOf K ho pref (by decide : 4 ≤ 6) sk c size
  obtain ⟨J⟩ := orderedIndex ho pref I (by decide)
  exact d30996 (value J) (inputs J ho pref)
end Cached8101.MT641Trace
