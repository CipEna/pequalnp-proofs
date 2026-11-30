import PEqualNP.Research.L_meta_8101.L_meta_8101_P9MatchedCharge
namespace Cached8101.Cross
open SixCore (core taggedInCore)
attribute [local irreducible] near core vertices pureSigns unusedSigns
set_option maxHeartbeats 750000
theorem fullCharge (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) (c) (full : (core K.A K.B (!c)).card=(paired f).card) :
    let j:=(pureSigns K f c).card+(mixed K f c).card
    let k:=(paired f).card; let d:=(incidentOwners f c).card
    let z:=edges (tagged f c) (tagged f (!c))
    d≤j ∧ k+d≤3*j ∧ 2*k+d≤z+2*j ∧ 4*k+d≤z+6*j := by
  have cut:=incidentBudget K ho pref c
  have u:=unpairedSize K ho pref c
  have n : (unpairedCoreSigns K f c).card≤(unpairedVertices K f c).card:=Finset.card_image_le
  have j:=Finset.card_union_le (liveLabels K f c) (unpairedCoreSigns K f c)
  have l : (liveLabels K f c).card≤(freeFor K f c).card:=Finset.card_le_card (Finset.filter_subset _ _)
  have split:=freePartition K f c
  have unused : (unusedSigns f).card+2=(paired f).card:=by unfold unusedSigns; exact sharedUnusedCount ho
  have pc:=partsCount K ho c
  dsimp only at cut ⊢
  omega
theorem squareCharge (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) (full : ∀c,(core K.A K.B c).card=(paired f).card) :
    ∃c,let k:=(paired f).card; let d:=(incidentOwners f c).card; let m:=(mixed K f c).card
       let z:=edges (core K.A K.B c) (core K.A K.B (!c))
       k+d+6≤z+3*m ∧ 2*d+2*k+6≤3*k+3*m ∧
       (m=0 → k=9 → d=0 ∧ 18≤z) ∧ (m=0 → k=10 → d≤2 ∧ 16+d≤z) := by
  have ex : ∃c,(pureSigns K f c).card≤(pureSigns K f (!c)).card := by
    by_cases h : (pureSigns K f false).card≤(pureSigns K f true).card
    · exact ⟨false,h⟩
    · exact ⟨true,by simpa using (Nat.le_of_not_ge h)⟩
  obtain ⟨c,small⟩:=ex
  have same (s) : tagged f s=core K.A K.B s := Finset.eq_of_subset_of_card_le (taggedInCore ho pref s)
    (by rw [taggedCount ho,full])
  have cut:=fullCharge K ho pref c (full (!c))
  dsimp only at cut
  rw [same c,same (!c)] at cut
  have pc:=partsCount K ho c
  refine ⟨c,?_⟩; dsimp only
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.fullCharge
#print axioms Cached8101.Cross.squareCharge

