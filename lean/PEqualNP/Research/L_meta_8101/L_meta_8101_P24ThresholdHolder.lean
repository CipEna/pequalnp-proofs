import PEqualNP.Research.L_meta_8101.L_meta_8101_P24HolderSpill
namespace Cached8101.Cross.BlockBudget.Front21
open FreeRoute (g G)
attribute [local irreducible] SixCore.core near vertices pureSigns
set_option maxHeartbeats 650000
theorem thresholdTagSpill {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R) (d:Nat) (positive:0<d)
    (ho:∀x,Owns K.A K.B x (f x)) (pref:PrefersSingles K.A K.B f):
    (∑s∈labelsAll K f c,R.n s*min (R.n s-1) (d-1))+
    (∑s∈freeFor K f c,g K f c s*(F.t s-d))≤(actual K f c).z:=by
  classical
  let T:=tagged f c;let Q:=tagged f (!c);let J:=freeFor K f c
  let base (p:V):=min (R.n (R.toPacking.label p)-1) (d-1)
  let large (p:V):=J.filter (fun s=>p∈G K f c s ∧ d<F.t s)
  have point p (pm:p∈T):base p≤degree Q p:=by
    have pg:p∈R.toPacking.group (R.toPacking.label p):=Finset.mem_filter.mpr ⟨pm,rfl⟩
    have h:=R.toPacking.groupIn pg;change R.n (R.toPacking.label p)≤degree Q p+1 at h
    exact (min_le_left _ _).trans (by omega)
  have account:(∑s∈labelsAll K f c,R.n s*min (R.n s-1) (d-1))=∑p∈T,base p:=by
    have map:(T:Set V).MapsTo R.toPacking.label ↑(labelsAll K f c):=R.toPacking.labels
    have eq (s):R.n s*min (R.n s-1) (d-1)=∑p∈R.toPacking.group s,base p:=by
      trans ∑p∈R.toPacking.group s,min (R.n s-1) (d-1)
      · simp only [Finset.sum_const,smul_eq_mul]
      · apply Finset.sum_congr rfl;intro p pm;exact congrArg (fun n=>min (R.n n-1) (d-1)) (Finset.mem_filter.mp pm).2.symm
    simp_rw [eq];unfold Packing.group;exact Finset.sum_fiberwise_of_maps_to map base
  have each p (pm:p∈T):base p+(∑s∈large p,(F.t s-d))≤degree Q p:=by
    by_cases pop:(large p).Nonempty
    · have cap:=holderGroups F ho pref p (large p) (fun s sm=>(Finset.mem_filter.mp sm).2.1)
      have total:(∑s∈large p,((F.t s-d)+d))=∑s∈large p,F.t s:=by
        apply Finset.sum_congr rfl;intro s sm;have ht:d<F.t s:=(Finset.mem_filter.mp sm).2.2;omega
      rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at total
      have pos:=Finset.card_pos.mpr pop
      have count:1≤(large p).card:=pos
      have pay:d≤(large p).card*d:=by simpa only [one_mul] using Nat.mul_le_mul_right d count
      have limit:base p≤d-1:=min_le_right _ _
      dsimp only [Q] at *;omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp pop,Finset.sum_empty,Nat.add_zero];exact point p pm
  have collect:(∑p∈T,∑s∈large p,(F.t s-d))=∑s∈J,g K f c s*(F.t s-d):=by
    simp only [large,Finset.sum_filter]
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro s _
    by_cases ht:d<F.t s
    · simp only [ht,and_true]
      rw [←Finset.sum_filter]
      have exactSet:T.filter (fun p=>p∈G K f c s)=G K f c s:=by
        ext p;simp only [Finset.mem_filter,and_iff_right_iff_imp];exact FreeRoute.taggedClearMem
      rw [exactSet,Finset.sum_const,smul_eq_mul]
    · have zero:F.t s-d=0:=by omega
      simp [ht,zero]
  rw [account,←collect,←Finset.sum_add_distrib,show (actual K f c).z=edges Q T from symmetric T Q]
  exact Finset.sum_le_sum each
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.thresholdTagSpill
