import PEqualNP.Research.L_meta_8101.L_meta_8101_NineWindowCertificate
import PEqualNP.Research.L_meta_8101.L_meta_8101_NineResidual
namespace Cached8101
open SixCore (core)

def RemainingGeometry (K : Candidate) (f : V → OperandId 20) : Prop :=
  (∀ c, (core K.A K.B c).card = 9 → (core K.A K.B (!c)).card = 10 →
    ∃ v : Nat → Prop, NO9Trace.Inputs v) ∧
  (∀ c j h p, Restricted.Frame K f c j h → (core K.A K.B c).card = 9 → p ∈ core K.A K.B c →
    p ∈ vertices K.A K.B h → 2 ≤ (sector K (!c) h).card →
    ∃ y w e, sector K (!c) (f p) = {y} ∧ backupsOf K f c p = {w} ∧
      ((core K.A K.B c).erase p \ (near y ∪ near w)) = {e} ∧ sector K (!c) h ⊆ near e ∧
      ((near y ∩ (core K.A K.B c).erase p).card = 4 ∨ (near w ∩ (core K.A K.B c).erase p).card = 4))

theorem certifiedInputsRemainder : CachedTarget ↔ ¬ ∃ (K : Candidate) (f : V → OperandId 20) (S : Finset V),
    (∀ v, Owns K.A K.B v (f v)) ∧ PrefersSingles K.A K.B f ∧ OptimalOwnerGeometry K f S ∧ CapacityBounds K (paired f).card ∧
    ((6 ≤ (paired f).card ∧ ((paired f).card = 6 → SixBoundary K)) ∨ ((paired f).card = 5 ∧ FiveLayoutBounds K f ∧
      EightCoreConditions K f ∧ CorePairTable finalNinePairs K ∧ NineGeometry K f ∧ NineTenRestrictions K f ∧ RemainingGeometry K f)) := by
  rw [nineWindowRemainder]
  constructor
  · rintro h ⟨K,f,S,ho,pref,geo,cap,rest⟩
    exact h ⟨K,f,S,ho,pref,geo,cap,rest.imp_right (fun ⟨five,lay,eig,tab,n,r,_⟩ => ⟨five,lay,eig,tab,n,r⟩)⟩
  · rintro h ⟨K,f,S,ho,pref,geo,cap,rest⟩
    apply h
    refine ⟨K,f,S,ho,pref,geo,cap,rest.imp_right ?_⟩
    rintro ⟨five,lay,eig,tab,n,r⟩
    refine ⟨five,lay,eig,tab,n,r,?_,?_⟩
    · intro c a b
      obtain ⟨w,⟨I⟩⟩ := (r c a b).2
      exact ⟨NO9Trace.value I,NO9Trace.inputs I⟩
    · exact fun _ _ _ _ fr nine pd ph two => Restricted.nineResidual K ho pref five fr nine pd ph two
end Cached8101
#print axioms Cached8101.certifiedInputsRemainder
#print axioms Cached8101.NO9Trace.inputs
