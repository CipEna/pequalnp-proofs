import PEqualNP.Research.L_meta_8101.L_meta_8101_P6TrimCandidate
import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101EightCoreSix
namespace Cached8101
open SixCore (core coreMem taggedInCore)
open Restricted
noncomputable def activeOppositeOwners (K : Candidate) (f : V→OperandId 20) (c : Bool) :=
  (core K.A K.B c \ tagged f c).filter fun u => (core K.A K.B (!c) ∩ vertices K.A K.B (f u)).Nonempty
theorem threeOwnersRepresent (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) {c}
    (b : (core K.A K.B (!c)).card=8) (few : (activeOppositeOwners K f c).card≤3) :
    ∃t : Bool, Nonempty (RecipSix.Diagram (decide ((pureSigns K f c).card=1)) t) := by
  classical
  have a := eightCoreWindow K c b
  have big : 9≤(core K.A K.B c).card := by rcases a with h|h <;> omega
  have sk := sharedSixOnEight K ho pref tight b
  obtain ⟨fr⟩ := NineAxes.frameOfPure K ho (uniquePureOnEight K ho pref tight b)
  obtain ⟨Z⟩ := TrimSix.singles K ho pref sk big b fr
  let U := core K.A K.B c \ tagged f c
  have sz : 3≤U.card := by change 3≤(core K.A K.B c \ tagged f c).card; rw [Finset.card_sdiff_of_subset (taggedInCore ho pref c),taggedCount ho,sk]; omega
  obtain ⟨J,act,ju,sj⟩ := Finset.exists_subsuperset_card_eq (Finset.filter_subset _ _ : activeOppositeOwners K f c⊆U) few sz
  have cap : ∀p∈core K.A K.B (!c), ∀u∈U, p∈vertices K.A K.B (f u) → u∈J :=
    fun p pd u um ph => act (Finset.mem_filter.mpr ⟨um,⟨p,Finset.mem_inter.mpr ⟨pd,ph⟩⟩⟩)
  let C : TrimSix.Codes K f c := ⟨fr,Z,J,ju,cap,(J.orderIsoOfFin sj).toEquiv⟩
  obtain ⟨I⟩ := TrimSix.rows C ho pref sk b
  exact ⟨_,TrimSix.realize I ho pref tight sk big b⟩
end Cached8101
#print axioms Cached8101.threeOwnersRepresent
