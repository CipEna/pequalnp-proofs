import PEqualNP.Research.L_meta_8101.L_meta_8101_P11SmallPhysical
namespace Cached8101.Cross.BlockBudget
open SixCore (core coreMem taggedInCore)
open ProfileRoute (h)
open Restricted (omissions omissionPencil omissionAbsent)
attribute [local irreducible] core near vertices omissions
set_option maxHeartbeats 750000
/-- A tagged holder and an omitted marker are disjoint. Markers on
the fringe must lie on the actual opposite owner's pencil. -/
theorem ownerHolderOmissions (K : Candidate) {f} (ho:∀v,Owns K.A K.B v (f v)) (c : Bool) {s}
    (sx:s∈unpairedCoreSigns K f c) : h K f c s+(omissions K c s).card≤(paired f).card+(actual K f c).w:=by
  classical
  obtain ⟨y,ym,rfl⟩:=Finset.mem_image.mp sx
  let T:=tagged f c; let U:=fringe K f c; let Y:=fringe K f (!c)
  let H:=tagHeld K f c (f y); let O:=omissions K c (f y)
  have apart : Disjoint H O:=Finset.disjoint_left.mpr (fun x xm om=>omissionAbsent om (Finset.mem_inter.mp xm).2)
  let N:=U.filter fun x=>x∈near y
  have incl : H∪O⊆T∪N:=by
    intro x xm; rcases Finset.mem_union.mp xm with xh|xo
    · exact Finset.mem_union_left _ (Finset.mem_inter.mp xh).1
    by_cases xt:x∈T
    · exact Finset.mem_union_left _ xt
    have oc : O⊆core K.A K.B c:=by unfold O omissions; exact Finset.filter_subset _ _
    have xcore:x∈core K.A K.B c:=oc xo
    have hit:=omissionPencil (coreMem.mp (Finset.mem_sdiff.mp ym).1).1 (ho y).1 xo
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨xcore,xt⟩,hit⟩)
  have le:=(Finset.card_le_card incl).trans (Finset.card_union_le _ _); rw [Finset.card_union_of_disjoint apart] at le
  have e:=Finset.single_le_sum (f:=degree U) (fun _ _=>Nat.zero_le _) (show y∈Y from ym)
  change N.card≤(actual K f c).w at e
  change H.card+O.card≤(paired f).card+_
  change H.card+O.card≤T.card+N.card at le
  exact le.trans (Nat.add_le_add (taggedCount ho c).le e)
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.ownerHolderOmissions
