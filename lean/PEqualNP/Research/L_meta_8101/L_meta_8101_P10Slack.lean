import PEqualNP.Research.L_meta_8101.L_meta_8101_P9StrictVisitors
namespace Cached8101.Cross.Packing
attribute [local irreducible] near
variable {T M : Finset V} {J : Finset (OperandId 20)} (D : Packing T M J)
set_option maxHeartbeats 750000
/-- If the incidence surplus cannot pay for another complete column of a label class, each outside tagged vertex misses a mate from that class. -/
theorem outsiderMiss (nz : ∀s∈J,(D.group s).Nonempty) {s} (sm : s∈J)
    (tight : edges T M+6*J.card<4*T.card+(D.group s).card) {r} (rt : r∈T) (rs : D.label r≠s) :
    ∃p∈D.group s,r∉near (D.mate p) := by
  classical
  by_contra! hn
  let H (j : OperandId 20):=if j=s then insert r (D.group j) else D.group j
  have sub (j) : D.group j⊆H j:=by unfold H; split <;> simp
  have into (j) : H j⊆T:=by
    unfold H; split
    · exact Finset.insert_subset_iff.mpr ⟨rt,Finset.filter_subset _ _⟩
    · exact Finset.filter_subset _ _
  have force (j) (p) (pg : p∈D.group j) (q) (qh : q∈H j) (ne : q≠p) : q∈near (D.mate p) := by
    have same (qg : q∈D.group j) : q∈near (D.mate p):=by
      obtain ⟨pt,ps⟩:=Finset.mem_filter.mp pg; obtain ⟨qt,qs⟩:=Finset.mem_filter.mp qg
      exact D.cross p pt q qt (ps.trans qs.symm) ne
    by_cases eq : j=s
    · subst j; simp only [H,if_pos rfl,Finset.mem_insert] at qh
      rcases qh with rfl|qg
      · exact hn p pg
      · exact same qg
    · exact same (by simpa only [H,if_neg eq] using qh)
  have cut:=D.weightedHolders H sub into nz force
  have miss : r∉D.group s:=fun x => rs (Finset.mem_filter.mp x).2
  have sz : (H s).card=(D.group s).card+1:=by simp [H,miss]
  have delta:=Finset.single_le_sum (f:=fun j => (D.group j).card*((H j).card-(D.group j).card)) (fun _ _ => Nat.zero_le _) sm
  rw [sz] at delta; simp only [Nat.add_sub_cancel_left,Nat.mul_one] at delta
  have slope:=Finset.sum_le_sum (s:=J) (fun j _ => (show 4*(D.group j).card≤(D.group j).card*((D.group j).card-1)+6 by
    have cap:=D.groupCapThree j; generalize (D.group j).card=n at cap ⊢; interval_cases n <;> decide))
  rw [←Finset.mul_sum,D.groupSum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at slope
  omega
end Cached8101.Cross.Packing
#print axioms Cached8101.Cross.Packing.outsiderMiss

