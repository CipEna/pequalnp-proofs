import PEqualNP.Research.L_meta_8101.L_meta_8101_P8GuardBudget
namespace Cached8101.Cross
open SixCore (core taggedInCore)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 450000

/-- A bound on actual incidence counts for every fully tagged shore,
irrespective of how its pure labels partition the tags. -/
theorem fullEnergy (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (full : (core K.A K.B (!c)).card=(paired f).card) (none : mixed K f c=∅) :
    2*(paired f).card≤edges (tagged f c) (tagged f (!c))+2*(pureSigns K f c).card ∧
    4*(paired f).card≤edges (tagged f c) (tagged f (!c))+6*(pureSigns K f c).card := by
  obtain ⟨D⟩:=fullTagPacking K ho pref full none
  simpa only [taggedCount ho] using D.energyBounds

theorem nineFullEnergy (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=9)
    (k : (paired f).card=9) (none : mixed K f c=∅) :
    18≤edges (core K.A K.B c) (core K.A K.B (!c)) := by
  have p:=partsCount K ho c
  rw [none,Finset.card_empty] at p
  have l:=(fullEnergy K ho pref (b.trans k.symm) none).2
  have r:=(fullEnergy K ho pref (c:=!c) (by simpa only [Bool.not_not] using a.trans k.symm)
    ((mixed_swap K f c).trans none)).2
  simp only [Bool.not_not] at r
  rw [symmetric (tagged f (!c))] at r
  have upper:=edgesMono (taggedInCore ho pref c) (taggedInCore ho pref (!c))
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.fullEnergy
#print axioms Cached8101.Cross.nineFullEnergy
