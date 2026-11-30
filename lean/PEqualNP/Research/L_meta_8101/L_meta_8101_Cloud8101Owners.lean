import PEqualNP.Research.L_meta_8101.L_meta_8101_NineFrameExchange
import PEqualNP.Research.L_meta_8101.L_meta_8101_SixSquareExclusion
import PEqualNP.Research.L_meta_8101.L_meta_8101_SixSharedNineEdge
namespace Cached8101
open SixCore (core)
open Matching (eligible TightSet leaves)
attribute [local irreducible] core vertices paired eligible

structure OptimalOwnerGeometry (K : Candidate) (f : V → OperandId 20) (S : Finset V) : Prop where
  minimum : ∀ g : V → OperandId 20, (∀ v, Owns K.A K.B v (g v)) → PrefersSingles K.A K.B g → (paired f).card ≤ (paired g).card
  tight : TightSet K (paired f).card S
  forest : ∀ T ⊆ S, T.Nonempty → ((S.biUnion (eligible K)).filter fun i => vertices K.A K.B i ⊆ T).card < T.card
  leafCount : 2*(paired f).card ≤ (leaves K S).card
  leafBackups : ∀ p ∈ leaves K S, Disjoint (backupsOf K f (color p) p) S
  saturated : S.image f = S.biUnion (eligible K)
  allTags : ∀ c, tagged f c ⊆ S

structure NineGeometry (K : Candidate) (f : V → OperandId 20) : Prop where
  active : ∀ c j h, Restricted.Frame K f c j h → 9 ≤ (core K.A K.B c).card → (core K.A K.B (!c)).card ≤ 9 →
    ¬ Disjoint (core K.A K.B c) (vertices K.A K.B h)
  thin : ∀ c j h, Restricted.Frame K f c j h → 10 ≤ (core K.A K.B c).card → (core K.A K.B (!c)).card ≤ 9 →
    (sector K (!c) h).card ≤ 1
  exceptional : ∀ c j h p, Restricted.Frame K f c j h → (core K.A K.B c).card = 9 → p ∈ core K.A K.B c →
    p ∈ vertices K.A K.B h → 2 ≤ (sector K (!c) h).card →
    (sector K (!c) (f p)).card = 1 ∧ (backupsOf K f c p).card = 1 ∧
      Disjoint (sector K (!c) (f p)) (sector K (!c) h) ∧ Restricted.Clean K f c ((core K.A K.B c).erase p)
  exchange : ∀ c j k h, Restricted.Frame K f c j h → Restricted.Frame K f (!c) k h →
    (core K.A K.B c).card = 9 → (core K.A K.B (!c)).card = 10 →
    Disjoint (core K.A K.B c) (vertices K.A K.B h) ∨ Restricted.NormalNineTen K c

def SixBoundary (K : Candidate) : Prop := ∀ c, (core K.A K.B c).card = 6 →
  (core K.A K.B (!c)).card ≠ 6 ∧ (core K.A K.B (!c)).card ≠ 9

theorem sixBoundary (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (six : (paired f).card = 6) : SixBoundary K := by
  intro c a
  refine ⟨fun b => sixSquareFalse K ho pref six (fun d => ?_), fun b => Restricted.sixSharedNineSix K ho pref six b (by simpa only [Bool.not_not] using a)⟩
  by_cases eq : d = c
  · exact eq ▸ a
  · exact (boolOpposite (Ne.symm eq)) ▸ b

set_option maxRecDepth 4096 in
theorem sixBoundaryCount : countPairs (fun a b => sizeTest 6 a b && sizeTest 6 b a &&
    decide ((a=6 → b≠6 ∧ b≠9) ∧ (b=6 → a≠6 ∧ a≠9))) = 179 := by decide

theorem ownerRemainder : CachedTarget ↔ ¬ ∃ (K : Candidate) (f : V → OperandId 20) (S : Finset V),
    (∀ v, Owns K.A K.B v (f v)) ∧ PrefersSingles K.A K.B f ∧ OptimalOwnerGeometry K f S ∧ CapacityBounds K (paired f).card ∧
    ((6 ≤ (paired f).card ∧ ((paired f).card = 6 → SixBoundary K)) ∨ ((paired f).card = 5 ∧
      FiveLayoutBounds K f ∧ EightCoreConditions K f ∧ CorePairTable finalNinePairs K ∧ NineGeometry K f)) := by
  constructor
  · rintro h ⟨K,_⟩
    exact h 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none
    apply exactRemainder.mpr
    rintro ⟨K,_⟩
    obtain ⟨f,S,ho,pref,tight,minimum⟩ := Matching.attainedDeficiency K
    have lower := Matching.allAtLeastFive K ho pref
    have geometry : OptimalOwnerGeometry K f S :=
      ⟨minimum,tight,Matching.forestBound K tight,Matching.leafBudget K tight,
        fun _ hp => Matching.leafExternal K ho pref tight hp,(Matching.saturation K ho pref tight).1,Matching.allTaggedInside K ho pref tight⟩
    apply none
    refine ⟨K,f,S,ho,pref,geometry,capacityBounds K ho pref lower,?_⟩
    by_cases five : (paired f).card = 5
    · exact .inr ⟨five,fiveLayouts K ho pref five,fiveEightCoreConditions K ho pref five,finalNineTable K ho pref five,
        ⟨fun _ _ _ => Restricted.mustUseThird K ho pref five, fun _ _ _ => Restricted.tenOppositeWidthOne K ho pref five,
          fun _ _ _ _ fr nine pd ph two => Restricted.nineExceptionalData K ho pref five fr nine pd ph two,fun _ _ _ _ => Restricted.normalizeNineTen K ho pref five⟩⟩
    · exact .inl ⟨by omega,sixBoundary K ho pref⟩
end Cached8101
#print axioms Cached8101.ownerRemainder
#print axioms Cached8101.sixBoundaryCount
