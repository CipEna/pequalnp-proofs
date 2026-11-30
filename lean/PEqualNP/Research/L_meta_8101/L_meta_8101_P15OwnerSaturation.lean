import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TaggedCuts
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15PhysicalPurePair
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15StateCuts
namespace Cached8101.Cross.BlockBudget
open SixCore (core taggedInCore)
open ProfileRoute (h)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1000000
theorem uniformOwners {α:Type} [DecidableEq α] (X:Finset α) (N H:α→Nat) (size:X.card≤3)
    (sum:(∑s∈X,N s)=6) (cap:∀s∈X,N s≤3 ∧ N s≤H s ∧ H s≤6) (budget:(∑s∈X,en (N s) (H s))≤6):
    ∀s∈X,H s=2:=by
  classical
  let excess:=fun s=>if H s=2 then 0 else 1
  have table:∀n:Fin 4,∀hh:Fin 7,n.val≤hh.val →
      3*n.val+(if hh.val=2 then 0 else 1)≤en n.val hh.val+4:=by decide
  have cost:=Finset.sum_le_sum (s:=X) (f:=fun s=>3*N s+excess s) (g:=fun s=>en (N s) (H s)+4)
    (fun s sm=>table ⟨_,Nat.lt_succ_of_le (cap s sm).1⟩ ⟨_,Nat.lt_succ_of_le (cap s sm).2.2⟩ (cap s sm).2.1)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,sum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at cost
  intro s sm;by_contra ne
  have pos:=Finset.single_le_sum (s:=X) (f:=excess) (fun _ _=>Nat.zero_le _) sm
  have eq:excess s=1:=by simp [excess,ne]
  omega

theorem noPurePrimary {K f S c} (C:State K f S c 6 9 9 2 2 0 ⟨6,3,3,2⟩)
    (R:ProfileRoute K f c) {i j} (ne:i≠j) (pair:pureSigns K f c={i,j})
    (n0:R.n i=0) (n1:R.n j=0):
    30≤12+h K f c i*(6-h K f c i)+h K f c j*(6-h K f c j):=by
  classical
  let X:=unpairedCoreSigns K f c;let O:=tagMarkers K f c;let H:=h K f c
  have mix:mixed K f c=∅:=Finset.card_eq_zero.mp C.mixedSize
  have parts (g:OperandId 20→Nat):(∑s∈labelsAll K f c,g s)=g i+g j+(∑s∈X,g s):=by
    rw [sumParts,pair,Finset.sum_pair ne,mix,Finset.sum_empty,Nat.add_zero]
  have size:X.card≤3:=by
    apply (Finset.card_image_le).trans
    change (core K.A K.B (!c) \ tagged f (!c)).card≤3
    rw [Finset.card_sdiff_of_subset (taggedInCore C.owns C.prefers (!c)),taggedCount C.owns,C.shared,C.rightSize]
  have count:=R.toPacking.groupSum
  change (∑s∈labelsAll K f c,R.n s)=(tagged f c).card at count
  rw [parts,n0,n1,taggedCount C.owns,C.shared] at count
  have cost:=R.totalCharges.1
  change (∑s∈labelsAll K f c,en (R.n s) (H s))≤(actual K f c).z at cost
  rw [parts,n0,n1,C.allocation] at cost
  have cap (s) (_:s∈X):R.n s≤3 ∧ R.n s≤H s ∧ H s≤6:=by
    refine ⟨R.toPacking.groupCapThree s,Finset.card_le_card (R.groupInHeld s),?_⟩
    exact (Finset.card_le_card (Finset.inter_subset_left (s₂:=vertices K.A K.B s) : tagHeld K f c s⊆tagged f c)).trans ((taggedCount C.owns c).trans C.shared).le
  have flat:=uniformOwners X R.n H size (by simpa only [Nat.zero_add] using count) cap (by simpa only [en,Nat.zero_mul,Nat.zero_add] using cost)
  have more:(∑s∈X,H s*O s)≤6:=by
    have eq:(∑s∈X,H s*O s)=2*∑s∈X,O s:=by rw [Finset.mul_sum];exact Finset.sum_congr rfl (fun s sm=>by rw [flat s sm])
    have om:=markerSum K C.owns c;rw [C.allocation] at om
    change (∑s∈X,O s)≤3 at om;omega
  have dm:=(R.splitDemand C.owns C.prefers).1
  change (paired f).card*((paired f).card-1)≤(actual K f c).z+(∑s∈labelsAll K f c,H s*O s) at dm
  rw [C.shared,C.allocation,parts] at dm
  have per (s):H s*O s≤H s*(6-H s):=by
    have om:=disjointMarkers (s:=s) (c:=c) C.owns;rw [C.shared] at om
    exact Nat.mul_le_mul_left _ (by change H s+O s≤6 at om;omega)
  have u:=per i;have v:=per j
  change 30≤6+(H i*O i+H j*O j+_) at dm
  change 30≤12+H i*(6-H i)+H j*(6-H j)
  omega
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.noPurePrimary
