import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ModeBudget
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11WindowFacts
namespace Cached8101.Cross.BlockBudget
open SixCore (core)
attribute [local irreducible] core vertices near pureSigns
set_option maxHeartbeats 800000
structure State (K : Candidate) (f : V→OperandId 20) (S : Finset V) (c : Bool)
    (k a b p q m : Nat) (D : Caps) : Prop where
  owns : ∀v,Owns K.A K.B v (f v)
  prefers : PrefersSingles K.A K.B f
  tight : Matching.TightSet K (paired f).card S
  shared : (paired f).card=k
  leftSize : (core K.A K.B c).card=a
  rightSize : (core K.A K.B (!c)).card=b
  pure : (pureSigns K f c).card=p
  otherPure : (pureSigns K f (!c)).card=q
  mixedSize : (mixed K f c).card=m
  allocation : actual K f c=D
  col : ∀v∈core K.A K.B (!c),degree (core K.A K.B c) v≤4
  row : ∀v∈core K.A K.B c,degree (core K.A K.B (!c)) v≤4
namespace State
variable {K f S c k a b p q m D} (C : State K f S c k a b p q m D)
include C
theorem flip : State K f S (!c) k b a q p m D.flip:=by
  exact ⟨C.owns,C.prefers,C.tight,C.shared,C.rightSize,by simpa only [Bool.not_not] using C.leftSize,
    C.otherPure,by simpa only [Bool.not_not] using C.pure,(by rw [mixed_swap]; exact C.mixedSize),
    (actualFlip K f c).trans (congrArg Caps.flip C.allocation),by simpa only [Bool.not_not] using C.row,
    by simpa only [Bool.not_not] using C.col⟩
theorem byCost {kind} {B : Cert} (seen : Seen K f c kind) (valid : CheckedFor kind B k a b 4 4) (cut : Cuts B k a b p q m D) : False:=by
  have no:=soundFor K C.owns C.prefers C.tight c B kind C.col C.row seen (by rwa [C.shared,C.leftSize,C.rightSize])
  rw [C.shared,C.leftSize,C.rightSize,C.pure,C.otherPure,C.mixedSize,C.allocation] at no
  exact no cut
theorem byInteger {bank mode} (allowed : Allowed K f c mode) (ok : BankOK bank a 7 4 4 11 9)
    (small : k≤7 ∧ b-k≤4 ∧ D.z≤11 ∧ D.y+D.w≤9 ∧ p≤2 ∧ m≤1)
    (no : ¬SmallProfile bank a k (b-k) p mode D) : False:=by
  have live:=finiteShore K C.owns C.prefers c (bank:=bank) (by rwa [C.leftSize]) C.col C.row allowed
    (by rw [C.shared]; exact small.1) (by rw [C.rightSize,C.shared]; exact small.2.1) (by rw [C.allocation]; exact small.2.2.1)
    (by rw [C.allocation]; exact small.2.2.2.1) (by rw [C.pure]; exact small.2.2.2.2.1)
    (by rw [C.mixedSize]; exact small.2.2.2.2.2)
  rw [C.leftSize,C.shared,C.rightSize,C.pure,C.allocation] at live
  exact no live
end State
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.State.byInteger
