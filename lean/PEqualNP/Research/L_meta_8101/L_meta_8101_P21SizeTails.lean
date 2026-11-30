import PEqualNP.Research.L_meta_8101.L_meta_8101_P21JointTail
namespace Cached8101.Cross.BlockBudget.Front21
def tailFor (a b:Nat):Nat:=if a=9 then (if b=11 then 1 else 3) else if a=10 ∧ b=9 then 4 else 2
theorem sizeTails {A B:Finset V} {c a b} (ap:A⊆sameColor c) (bp:B⊆sameColor (!c))
    (ha:A.card=a) (hb:B.card=b) (edge:edges A B=16)
    (sizes:(a=9 ∧ b=10) ∨ (a=9 ∧ b=11) ∨ (a=10 ∧ b=10)):
    excess A B 2≤tailFor a b ∧ excess B A 2≤tailFor b a:=by
  constructor
  · apply Density.tailBound ap bp;rw [ha,hb,edge]
    rcases sizes with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  · apply Density.tailBound bp (by simpa only [Bool.not_not] using ap);rw [ha,hb,symmetric B A,edge]
    rcases sizes with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.sizeTails
