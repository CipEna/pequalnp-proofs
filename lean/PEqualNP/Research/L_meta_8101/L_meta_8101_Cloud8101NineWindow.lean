import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101Owners
import PEqualNP.Research.L_meta_8101.L_meta_8101_NineWindowIndex
namespace Cached8101
open SixCore (core)

def NineTenRestrictions (K : Candidate) (f : V → OperandId 20) : Prop :=
  ∀ c, (core K.A K.B c).card = 9 → (core K.A K.B (!c)).card = 10 →
    (∀ j k h, Restricted.Frame K f c j h → Restricted.Frame K f (!c) k h →
      Disjoint (core K.A K.B c) (vertices K.A K.B h)) ∧
    ∃ w : Restricted.NineWindow c, Nonempty (Restricted.NineIndex w)

theorem nineWindowRemainder : CachedTarget ↔ ¬ ∃ (K : Candidate) (f : V → OperandId 20) (S : Finset V),
    (∀ v, Owns K.A K.B v (f v)) ∧ PrefersSingles K.A K.B f ∧ OptimalOwnerGeometry K f S ∧ CapacityBounds K (paired f).card ∧
    ((6 ≤ (paired f).card ∧ ((paired f).card = 6 → SixBoundary K)) ∨ ((paired f).card = 5 ∧
      FiveLayoutBounds K f ∧ EightCoreConditions K f ∧ CorePairTable finalNinePairs K ∧ NineGeometry K f ∧ NineTenRestrictions K f)) := by
  rw [ownerRemainder]
  constructor
  · rintro h ⟨K,f,S,ho,pref,geo,cap,r⟩
    exact h ⟨K,f,S,ho,pref,geo,cap,r.imp_right (fun ⟨five,lay,eig,tab,n,_⟩ => ⟨five,lay,eig,tab,n⟩)⟩
  · rintro h ⟨K,f,S,ho,pref,geo,cap,r⟩
    apply h
    refine ⟨K,f,S,ho,pref,geo,cap,r.imp_right ?_⟩
    rintro ⟨five,lay,eig,tab,n⟩
    refine ⟨five,lay,eig,tab,n,?_⟩
    intro c a b
    obtain ⟨m⟩ := Restricted.nineTenWindow K ho pref five a b
    exact ⟨fun _ _ _ fr fo => Restricted.nineTenDisjoint K ho pref five fr fo a b,⟨m,Restricted.indexWindow m⟩⟩
end Cached8101
#print axioms Cached8101.nineWindowRemainder
#print axioms Cached8101.Restricted.normalNineTenFalse
#print axioms Cached8101.Restricted.indexWindow
