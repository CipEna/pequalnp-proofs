import PEqualNP.Research.L_meta_8101.L_meta_8101_PeerSevenCandidate
import PEqualNP.Research.L_meta_8101.L_meta_8101_ER711Conflict
namespace Cached8101.Restricted
open SixCore (core)
theorem noSevenElevenEight (K : Candidate) {f : V → OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (seven : (paired f).card=7)
    {c} (a : (core K.A K.B c).card=11) (b : (core K.A K.B (!c)).card=8) : False := by
  obtain ⟨L⟩ := elevenEightLoads K ho pref a b
  obtain ⟨H⟩ := sevenPeerPair K ho pref tight seven a b L
  obtain ⟨I⟩ := PeerSeven.indexPeer K ho pref tight seven a b L H
  obtain ⟨D⟩ := PeerSeven.diagramOf I ho pref tight seven
  exact ER711Trace.impossible D
end Cached8101.Restricted
#print axioms Cached8101.Restricted.noSevenElevenEight
