import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenElevenEightExcluded
import PEqualNP.Research.L_meta_8101.L_meta_8101_PeerSixCandidate
import PEqualNP.Research.L_meta_8101.L_meta_8101_ER611Conflict
namespace Cached8101.Restricted
open SixCore (core)
theorem noSixElevenEight (K : Candidate) {f : V → OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (six : (paired f).card=6)
    {c} (a : (core K.A K.B c).card=11) (b : (core K.A K.B (!c)).card=8) : False := by
  obtain ⟨L⟩ := elevenEightLoads K ho pref a b
  obtain ⟨H⟩ := sixPeers K ho pref six a b L
  obtain ⟨I⟩ := PeerSix.indexPeer K ho pref tight six a b L H
  obtain ⟨D⟩ := PeerSix.diagramOf I ho pref tight six
  exact ER611Trace.impossible D
theorem noElevenEight (K : Candidate) {f : V → OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S)
    {c} (a : (core K.A K.B c).card=11) (b : (core K.A K.B (!c)).card=8) : False := by
  have lo := allAtLeastSix K ho pref
  have upper := Finset.card_le_card (SixCore.taggedInCore ho pref (!c))
  rw [taggedCount ho,b] at upper
  have cases : (paired f).card=6 ∨ (paired f).card=7 ∨ (paired f).card=8 := by omega
  rcases cases with six|seven|eight
  · exact noSixElevenEight K ho pref tight six a b
  · exact noSevenElevenEight K ho pref tight seven a b
  · exact noEightElevenEight K ho pref tight eight a b
end Cached8101.Restricted
#print axioms Cached8101.Restricted.noSixElevenEight
#print axioms Cached8101.Restricted.noElevenEight
