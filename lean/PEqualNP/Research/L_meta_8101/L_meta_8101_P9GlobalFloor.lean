import PEqualNP.Research.L_meta_8101.L_meta_8101_P9DenseSquare
namespace Cached8101.Cross
open SixCore (core taggedInCore)
attribute [local irreducible] near core pureSigns unusedSigns
set_option maxHeartbeats 750000
theorem incidentSymmetry (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v)) (c) :
    (incidentOwners f c).card=(incidentOwners f (!c)).card := by
  classical
  have inj (s) : Set.InjOn f ↑(incidentOwners f s) := by
    intro p pm q qm eq
    have a:=mem_sameColor.mp (Finset.mem_filter.mp (Finset.mem_filter.mp pm).1).1
    have b:=mem_sameColor.mp (Finset.mem_filter.mp (Finset.mem_filter.mp qm).1).1
    exact sameOwnerInjective ho (a.trans b.symm) eq
  have flip (s) : (incidentOwners f s).image f⊆(incidentOwners f (!s)).image f := by
    intro j jm; obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp jm
    obtain ⟨pt,m,mt,mp,adj⟩:=Finset.mem_filter.mp pm
    apply Finset.mem_image.mpr; refine ⟨m,?_,mp.symm⟩
    apply Finset.mem_filter.mpr; simp only [Bool.not_not]
    exact ⟨mt,p,pt,mp.symm,near_mem.mpr (near_mem.mp adj).symm⟩
  have eq:=Finset.Subset.antisymm (flip c) (by simpa only [Bool.not_not] using flip (!c))
  rw [←Finset.card_image_of_injOn (inj c),←Finset.card_image_of_injOn (inj (!c)),eq]
theorem slotsCap (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c) :
    (liveLabels K f c ∪ unpairedCoreSigns K f c).card≤
      (pureSigns K f c).card+(mixed K f c).card+((core K.A K.B (!c)).card-(paired f).card) := by
  have u:=unpairedSize K ho pref c
  have n : (unpairedCoreSigns K f c).card≤(unpairedVertices K f c).card:=Finset.card_image_le
  have j:=Finset.card_union_le (liveLabels K f c) (unpairedCoreSigns K f c)
  have l : (liveLabels K f c).card≤(freeFor K f c).card:=Finset.card_le_card (Finset.filter_subset _ _)
  have split:=freePartition K f c
  have unused : (unusedSigns f).card+2=(paired f).card:=by unfold unusedSigns; exact sharedUnusedCount ho
  have pc:=partsCount K ho c
  omega
/-- The two label budgets can be minimized jointly: the same matched-diagonal charge occurs on both shores. All edges counted here are tagged-to-tagged. -/
theorem globalMatchedFloor (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c) :
    let k:=(paired f).card; let d:=(incidentOwners f c).card
    let u:=(core K.A K.B c).card-k; let v:=(core K.A K.B (!c)).card-k
    let m:=(mixed K f c).card; let j:=(k-2+m+u+v)/2
    let z:=edges (tagged f c) (tagged f (!c))
    d≤j ∧ k+d≤3*j ∧ 2*k+d≤z+2*j ∧ 4*k+d≤z+6*j := by
  let L:=(liveLabels K f c ∪ unpairedCoreSigns K f c).card
  let R:=(liveLabels K f (!c) ∪ unpairedCoreSigns K f (!c)).card
  have left:=incidentBudget K ho pref c; dsimp only at left
  have right:=incidentBudget K ho pref (!c); dsimp only at right
  simp only [Bool.not_not] at right
  rw [←incidentSymmetry K ho c,symmetric (tagged f (!c)) (tagged f c)] at right
  have l:=slotsCap K ho pref c
  have r:=slotsCap K ho pref (!c)
  have p:=partsCount K ho c
  have q:=partsCount K ho (!c)
  simp only [Bool.not_not] at r q
  dsimp only
  by_cases small : L≤R
  · change (liveLabels K f c ∪ unpairedCoreSigns K f c).card≤(liveLabels K f (!c) ∪ unpairedCoreSigns K f (!c)).card at small
    omega
  · change ¬(liveLabels K f c ∪ unpairedCoreSigns K f c).card≤(liveLabels K f (!c) ∪ unpairedCoreSigns K f (!c)).card at small
    omega
end Cached8101.Cross
#print axioms Cached8101.Cross.globalMatchedFloor

