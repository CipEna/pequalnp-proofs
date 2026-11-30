import PEqualNP.Research.L_meta_8101.L_meta_8101_AX2AllInputs
import PEqualNP.Research.L_meta_8101.L_meta_8101_AX2TraceBlock17
namespace Cached8101.AX2Trace
open AsymSix
set_option maxRecDepth 8000
theorem impossible (K : Candidate) {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (six : (paired f).card = 6) {c} (large : (SixCore.core K.A K.B c).card = 6+2) (small : (SixCore.core K.A K.B (!c)).card = 6) : False := by
  obtain ⟨I⟩ := indexOf K ho pref six large small
  exact d40263 (value I) (inputs I ho pref)
end Cached8101.AX2Trace
