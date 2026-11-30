import PEqualNP.Research.L_meta_8101.L_meta_8101_SQ711AllInputs
import PEqualNP.Research.L_meta_8101.L_meta_8101_SQ711TraceBlock14
namespace Cached8101.SQ711Trace
open CorePair
set_option linter.unusedVariables false
set_option maxRecDepth 8000
theorem impossible (K : Candidate) {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (sk : (paired f).card=7) {c} (aa : (SixCore.core K.A K.B c).card = 8) (bb : (SixCore.core K.A K.B (!c)).card = 8) : False := by
  have coresz (d) : (SixCore.core K.A K.B d).card=8 := by
    by_cases e : d=c
    · exact e ▸ aa
    · exact (boolOpposite (Ne.symm e)) ▸ bb
  have size (d) : (SixCore.core K.A K.B (shore c d)).card = (⟨7,1,1⟩ : Shape).n d := by cases d <;> first | exact aa | exact bb
  obtain ⟨I⟩ := indexOf K ho pref (by decide : 4 ≤ 7) sk c size
  obtain ⟨J⟩ := orderedIndex ho pref I (by decide)
  exact d42870 (value J) (inputs J sk coresz ho pref)
end Cached8101.SQ711Trace
