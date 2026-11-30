import PEqualNP.Research.L_meta_8101.L_meta_8101_P21ActualPair
namespace Cached8101.Cross.BlockBudget.Front21
open SixCore (core)
open ProfileRoute (v)
attribute [local irreducible] core vertices near pureSigns
theorem paidOnce (α β a d t g b r t' g' u w:Nat):
    α*(u*holderSlots a d t g u w)+β*(w*holderSlots b r t' g' w u)≤
      (if 0<u ∧ 0<w then 0 else max (α*(u*holderSlots a d t g u 0)) (β*(w*holderSlots b r t' g' w 0))):=by
  cases u <;> cases w <;> simp [holderSlots]
noncomputable def relaxed {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R) (r α:Nat) (s:OperandId 20):Nat:=
  α*(v K f c s*holderSlots (core K.A K.B (!c)).card r (F.t s) (FreeRoute.g K f c s) (v K f c s) 0)
noncomputable def holders (K:Candidate) (f:V→OperandId 20) (c:Bool):Nat:=
  ∑s∈unpairedCoreSigns K f (!c),(core K.A K.B (!c)∩vertices K.A K.B s).card
theorem weightedSameSign {K f c} {R:ProfileRoute K f c} {Q:ProfileRoute K f (!c)}
    (F:FreeRoute K f c R) (G:FreeRoute K f (!c) Q)
    (ho:∀z,Owns K.A K.B z (f z)) (pref:PrefersSingles K.A K.B f) (α β r d:Nat)
    (row:∀z∈core K.A K.B c,degree (core K.A K.B (!c)) z≤r)
    (col:∀z∈core K.A K.B (!c),degree (core K.A K.B c) z≤d):
    α*holders K f c+β*holders K f (!c)≤
      ((∑s∈pureSigns K f c,relaxed F r α s)+(∑s∈pureSigns K f (!c),relaxed G d β s))+
      ∑s∈mixed K f c,if 0<v K f c s ∧ 0<v K f (!c) s then 0 else max (relaxed F r α s) (relaxed G d β s):=by
  classical
  let L (s:OperandId 20):=α*(v K f c s*slots F r s)
  let H (s:OperandId 20):=β*(v K f (!c) s*slots G d s)
  have lh:α*holders K f c≤∑s∈freeFor K f c,L s:=by
    simpa only [L,holders,Finset.mul_sum] using Nat.mul_le_mul_left α (collectiveHolders F ho pref row)
  have rh:β*holders K f (!c)≤∑s∈freeFor K f (!c),H s:=by
    simpa only [H,holders,Finset.mul_sum] using Nat.mul_le_mul_left β (collectiveHolders G ho pref (by simpa only [Bool.not_not] using col))
  rw [freeParts] at lh rh;rw [mixed_swap] at rh
  have leL (s):L s≤relaxed F r α s:=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (dropOpp ..))
  have leH (s):H s≤relaxed G d β s:=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (dropOpp ..))
  have one (s):L s+H s≤(if 0<v K f c s ∧ 0<v K f (!c) s then 0 else max (relaxed F r α s) (relaxed G d β s)):=by
    simpa only [L,H,slots,relaxed,Bool.not_not] using paidOnce α β (core K.A K.B (!c)).card r
      (F.t s) (FreeRoute.g K f c s) (core K.A K.B c).card d (G.t s) (FreeRoute.g K f (!c) s) (v K f c s) (v K f (!c) s)
  have pl:=Finset.sum_le_sum (s:=pureSigns K f c) (fun s _=>leL s)
  have ph:=Finset.sum_le_sum (s:=pureSigns K f (!c)) (fun s _=>leH s)
  have mx:=Finset.sum_le_sum (s:=mixed K f c) (fun s _=>one s)
  rw [Finset.sum_add_distrib] at mx;omega
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.weightedSameSign
