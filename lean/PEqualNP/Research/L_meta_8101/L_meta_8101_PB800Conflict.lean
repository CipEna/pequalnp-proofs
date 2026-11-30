import PEqualNP.Research.L_meta_8101.L_meta_8101_PB800AllInputs
import PEqualNP.Research.L_meta_8101.L_meta_8101_PB800TraceBlock06
namespace Cached8101.PB800Trace
open CorePair
set_option linter.unusedVariables false
set_option maxRecDepth 8000
theorem impossible (K : Candidate) {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (sk : (paired f).card=8) {c} (aa : (SixCore.core K.A K.B c).card = 8) (bb : (SixCore.core K.A K.B (!c)).card = 8) : False := by
  have count := sk
  have all := eightAllTagged K ho pref sk aa bb
  have size (d) : (SixCore.core K.A K.B (shore c d)).card = (⟨8,0,0⟩ : Shape).n d := by cases d <;> first | exact aa | exact bb
  obtain ⟨I⟩ := indexOf K ho pref (by decide : 4 ≤ 8) sk c size
  obtain ⟨J⟩ := orderedIndex ho pref I (by decide)
  exact d22967 (value J) (inputs J count all ho pref)
end Cached8101.PB800Trace
