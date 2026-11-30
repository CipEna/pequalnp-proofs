import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101ExteriorFloor
import PEqualNP.Research.L_meta_8101.L_meta_8101_MT720Conflict
import PEqualNP.Research.L_meta_8101.L_meta_8101_PB800Conflict
import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenTenPurity
import PEqualNP.Research.L_meta_8101.L_meta_8101_FourPoolGlobal
namespace Cached8101
open SixCore (core)
attribute [local irreducible] core paired

theorem sevenOppositeTen (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (seven : (paired f).card=7)
    {c} (small : (core K.A K.B (!c)).card = 7) : (core K.A K.B c).card=10 := by
  rcases sevenNeedsNineOrTen K ho pref seven small with n|t
  · exact (MT720Trace.impossible K ho pref seven n small).elim
  · exact t

theorem allPairedNeedsNine (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (all : ∀ c, core K.A K.B c = tagged f c) : 9 ≤ (paired f).card := by
  have sz (d) : (core K.A K.B d).card = (paired f).card := by rw [all,taggedCount ho]
  have lo := allAtLeastSix K ho pref
  by_contra! small
  have opt : (paired f).card=6 ∨ (paired f).card=7 ∨ (paired f).card=8 := by omega
  rcases opt with six|seven|eight
  · have := sixNeedsEight K ho pref six false
    rw [sz] at this; omega
  · have wrong := sevenOppositeTen K ho pref seven (c := false) ((sz (!false)).trans seven)
    rw [sz] at wrong; omega
  · exact PB800Trace.impossible K ho pref eight (c := false) ((sz false).trans eight) ((sz (!false)).trans eight)

def MatchedGeometry (K : Candidate) (f : V → OperandId 20) (S : Finset V) :=
    ExteriorGeometry K f S ∧
    ((paired f).card=7 → ∀ c, (core K.A K.B (!c)).card=7 →
      (core K.A K.B c).card=10 ∧ (pureSigns K f (!c)).card=1 ∧ 2≤(pureSigns K f c).card) ∧
    ((paired f).card=8 → ∀ c, (core K.A K.B c).card=8 → (core K.A K.B (!c)).card ≠ 8) ∧
    ((∀ c, core K.A K.B c = tagged f c) → 9 ≤ (paired f).card) ∧
    (∀ c, 8 ≤ (core K.A K.B c).card → 4 ≤ (Restricted.activePool K f c).card)

theorem matchedExteriorRemainder : CachedTarget ↔ ¬ ∃ (K : Candidate) (f : V → OperandId 20) (S : Finset V), MatchedGeometry K f S := by
  constructor
  · rintro target ⟨K,_⟩
    exact target 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none
    apply exteriorFloorRemainder.mpr
    rintro ⟨K,f,S,g⟩
    have ho := g.1
    have pref := g.2.1
    refine none ⟨K,f,S,g,?_,fun eight _ p q => PB800Trace.impossible K ho pref eight p q,allPairedNeedsNine K ho pref,fun _ => Restricted.poolNeedsFour K ho pref (allAtLeastSix K ho pref)⟩
    intro seven c small
    have t := sevenOppositeTen K ho pref seven small
    have pur := Restricted.sevenTenPurity K ho pref seven t small
    exact ⟨t,pur.1,pur.2.1⟩
end Cached8101
#print axioms Cached8101.PB800Trace.impossible
#print axioms Cached8101.MT720Trace.impossible
#print axioms Cached8101.allPairedNeedsNine
#print axioms Cached8101.matchedExteriorRemainder

