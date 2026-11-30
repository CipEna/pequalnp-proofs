import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Rectangles
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
open Restricted (omissions omissionAbsent omissionPencil)
attribute [local irreducible] core vertices near pureSigns omissions
set_option maxHeartbeats 950000
theorem heldOmittedBudget (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) (c s) :
    (tagHeld K f c s).card+(omissions K c s).card≤(core K.A K.B c).card := by
  have sub : tagHeld K f c s⊆core K.A K.B c:=Finset.inter_subset_left.trans (taggedInCore ho pref c)
  have om : omissions K c s⊆core K.A K.B c:=by unfold omissions; exact Finset.filter_subset _ _
  have apart : Disjoint (tagHeld K f c s) (omissions K c s):=Finset.disjoint_left.mpr (fun _ hp op => omissionAbsent op (Finset.mem_inter.mp hp).2)
  rw [←Finset.card_union_of_disjoint apart]
  exact Finset.card_le_card (Finset.union_subset sub om)

theorem oppositeOmitCap (K : Candidate) {f : V→OperandId 20} (c s)
    (two : 2≤(tagHeld K f (!c) s).card) : (omissions K c s).card≤1 := by
  obtain ⟨p,ph,q,qh,diff⟩:=Finset.one_lt_card.mp two
  have cut (v) (vh : v∈tagHeld K f (!c) s) : omissions K c s⊆near v :=
    omissionPencil (mem_sameColor.mp (Finset.mem_filter.mp (Finset.mem_inter.mp vh).1).1) (Finset.mem_inter.mp vh).2
  exact (Finset.card_le_card (Finset.subset_inter (cut p ph) (cut q qh))).trans (commonSmall _ _ diff)

private theorem balancedProduct (x y n : Nat) (h : x+y≤n) : 4*(x*y)≤n*n := by
  have z:=Nat.mul_self_le_mul_self h
  by_cases le : x≤y
  · obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le le; nlinarith
  · obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_ge le); nlinarith

/-- Charge both shores of one physical sign. Two opposite holders leave at most one usable pencil. -/
theorem twoShoreRectangle (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) (c s) :
    let a:=(core K.A K.B c).card; let b:=(core K.A K.B (!c)).card
    4*(pencilCost K f c s+pencilCost K f (!c) s)≤max (4*(a+b)) (max (a*a+4) (b*b+4)) := by
  let h:=(tagHeld K f c s).card; let t:=(tagHeld K f (!c) s).card
  let x:=(omissions K c s).card; let y:=(omissions K (!c) s).card
  let a:=(core K.A K.B c).card; let b:=(core K.A K.B (!c)).card
  change 4*(h*x+t*y)≤max (4*(a+b)) (max (a*a+4) (b*b+4))
  have A : h+x≤a:=heldOmittedBudget K ho pref c s
  have B : t+y≤b:=heldOmittedBudget K ho pref (!c) s
  have cx (z : 2≤t) : x≤1:=oppositeOmitCap K c s z
  have cy (z : 2≤h) : y≤1:=oppositeOmitCap K (!c) s (by simpa only [Bool.not_not] using z)
  have leOne (u v : Nat) (v1 : v≤1) : u*v≤u:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left u v1
  by_cases u : 2≤h <;> by_cases v : 2≤t
  · have l:=leOne h x (cx v); have r:=leOne t y (cy u); omega
  · have l:=balancedProduct h x a A
    have r:=leOne t y (cy u); omega
  · have l:=leOne h x (cx v)
    have r:=balancedProduct t y b B; omega
  · have l : h*x≤x:=by rw [Nat.mul_comm]; exact leOne _ _ (by omega)
    have r : t*y≤y:=by rw [Nat.mul_comm]; exact leOne _ _ (by omega)
    omega

end Cached8101.Cross
#print axioms Cached8101.Cross.twoShoreRectangle
