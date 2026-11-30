import PEqualNP.Research.L_meta_8101.L_meta_8101_P10NineWide
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10SparseSquare
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] near vertices core pureSigns
set_option maxHeartbeats 800000
theorem frontierDegree (K : Candidate) (c) {b : Nat}
    (ha : (core K.A K.B c).card=9) (hb : (core K.A K.B (!c)).card=b) (pick : b=9 ∨ b=10)
    (e : edges (core K.A K.B c) (core K.A K.B (!c))=9+b-5) :
    (∀q∈core K.A K.B (!c),degree (core K.A K.B c) q≤4) ∧
    (∀q∈core K.A K.B c,degree (core K.A K.B (!c)) q≤4) := by
  let A:=core K.A K.B c; let B:=core K.A K.B (!c)
  have ap : A⊆sameColor c:=fun _ hm => mem_sameColor.mpr (coreMem.mp hm).1
  have bp : B⊆sameColor (!c):=fun _ hm => mem_sameColor.mpr (coreMem.mp hm).1
  have t1 : ∀d : Fin 6,admissibleDegree 9 b (9+b-5) d.val=true → d.val≤4:=by rcases pick with rfl|rfl <;> decide
  have t2 : ∀d : Fin 6,admissibleDegree b 9 (9+b-5) d.val=true → d.val≤4:=by rcases pick with rfl|rfl <;> decide
  constructor
  · intro v vb; have deg:=selectedDegree ap bp vb; change admissibleDegree A.card B.card (edges A B) _=true at deg
    change A.card=9 at ha; change B.card=b at hb; change edges A B=_ at e
    rw [ha,hb,e] at deg; exact t1 ⟨_,Nat.lt_succ_of_le (maxDegree _ _)⟩ deg
  · intro v va; have deg:=selectedDegree bp (by simpa only [Bool.not_not] using ap) va
    change admissibleDegree B.card A.card (edges B A) _=true at deg
    change A.card=9 at ha; change B.card=b at hb; change edges A B=_ at e
    rw [hb,ha,symmetric B A,e] at deg; exact t2 ⟨_,Nat.lt_succ_of_le (maxDegree _ _)⟩ deg

theorem positivePure (K : Candidate) {f : V→OperandId 20} (ho : ∀p,Owns K.A K.B p (f p))
    (pref : PrefersSingles K.A K.B f) (c) (big : 0<(paired f).card) : 1≤(pureSigns K f c).card:=by
  obtain ⟨v,vm⟩:=Finset.card_pos.mp ((taggedCount ho c).symm ▸ big)
  obtain ⟨s,sm,_⟩:=corePureSign K ho (taggedInCore ho pref c vm)
  exact Finset.card_pos.mpr ⟨s,sm⟩
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.frontierDegree
