import PEqualNP.Research.L_meta_8101.L_meta_8101_P22ClearFringeCover
namespace Cached8101.Cross.BlockBudget.Front21
attribute [local irreducible] near pureSigns
set_option maxHeartbeats 900000

/-- The threshold bound with only the four incidence totals as parameters.
Each remaining clear fringe holder costs at least d+1 tagged incidences. -/
theorem pureFringeBudget {K f c} (R:ProfileRoute K f c) (F:FreeRoute K f c R)
    (ho:∀x,Owns K.A K.B x (f x)) (d:Nat):
    ((fringe K f c).card-(actual K f c).w-
      (∑s∈pureSigns K f c,if max (R.n s) (F.t s)≤d then FreeRoute.b K f c s else 0))*(d+1)≤(actual K f c).x:=by
  classical
  let U:=fringe K f c;let O:=fringe K f (!c);let Q:=tagged f (!c)
  let T:=clearOf U O;let L:=T.filter (fun q=>degree Q q≤d);let H:=T\L
  let mass:=∑s∈pureSigns K f c,if max (R.n s) (F.t s)≤d then FreeRoute.b K f c s else 0
  have low:L.card≤mass:=lowClearFringe R F ho d
  have miss:=missedCost U O
  change U.card≤T.card+(actual K f c).w at miss
  have split:=Finset.card_sdiff_add_card_eq_card (show L⊆T from Finset.filter_subset ..)
  change H.card+L.card=T.card at split
  have many:U.card-(actual K f c).w-mass≤H.card:=by omega
  have high:=Finset.sum_le_sum (s:=H) (fun q qm=>show d+1≤degree Q q by
    obtain ⟨qt,notLow⟩:=Finset.mem_sdiff.mp qm
    by_contra! fail
    exact notLow (Finset.mem_filter.mpr ⟨qt,by omega⟩))
  have cost:H.card*(d+1)≤∑q∈H,degree Q q:=by simpa only [Finset.sum_const,smul_eq_mul] using high
  have hu:H⊆U:=Finset.sdiff_subset.trans (show T⊆U from Finset.sdiff_subset)
  refine (Nat.mul_le_mul_right _ many).trans (cost.trans ?_)
  exact (Finset.sum_le_sum_of_subset (f:=degree Q) hu).trans_eq (symmetric Q U)
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.pureFringeBudget
