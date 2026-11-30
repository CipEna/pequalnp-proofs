import PEqualNP.Research.L_meta_8101.L_meta_8101_P6TenThinProfile
import PEqualNP.Research.L_meta_8101.L_meta_8101_P6TenTwoWidths
namespace Cached8101
open SixCore (core)
open Restricted
def EightProfile (K : Candidate) (f : V→OperandId 20) (S : Finset V) :=
  TenAcrossGeometry K f S ∧ (∀c,(core K.A K.B (!c)).card=8 → let n := ((activePool K f c).filter fun t => (sector K c t).card≤2).card; 1≤n ∧ n≤2) ∧ ∀c, (core K.A K.B (!c)).card=8 → ∀s∈activePool K f c, (sector K c s).card≤1 →
    ∃fr : SmallFrame K f c, ∃u∈core K.A K.B c \ tagged f c, sector K c s={u} ∧
      (∀w∈core K.A K.B c \ tagged f c,w≠u → (coreClients K f (!c) w).card=1) ∧
      ((s∈secondary K f c fr.j ∧ ∀p∈core K.A K.B (!c) \ tagged f (!c),TightSpare K f c fr p) ∨
       (s∉secondary K f c fr.j ∧ 3≤(tagged f (!c) ∩ vertices K.A K.B (f u)).card))
theorem eightProfileRemainder : CachedTarget ↔ ¬∃(K : Candidate) (f : V→OperandId 20) (S : Finset V), EightProfile K f S := by
  constructor
  · rintro goal ⟨K,_⟩
    exact goal 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none
    apply tenAcrossRemainder.mpr
    rintro ⟨K,f,S,g⟩
    have w := g.1.1.1.1.1.1.1.1.1.1.1
    refine none ⟨K,f,S,g,fun c b => ?_,fun _ b _ m small => thinProfile K w.1 w.2.1 w.2.2.1.tight b m small⟩
    exact oneOrTwoNarrow K w.1 w.2.1 w.2.2.1.tight (tenAcrossEight K w.1 w.2.1 w.2.2.1.tight b).1 b
end Cached8101
#print axioms Cached8101.eightProfileRemainder
