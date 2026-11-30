import PEqualNP.Research.L_meta_8101.L_meta_8101_P9StrictVisitors
namespace Cached8101.Cross.Packing
attribute [local irreducible] near
variable {T M : Finset V} {J : Finset (OperandId 20)} (D : Packing T M J)
set_option maxHeartbeats 800000
theorem visitorsGainTwo (H : OperandId 20→Finset V) (P : Finset (OperandId 20)) (pj : P⊆J)
    (sub : ∀s,D.group s⊆H s) (inside : ∀s,H s⊆T) (nz : ∀s∈J,(D.group s).Nonempty)
    (force : ∀s,∀p∈D.group s,∀q∈H s,q≠p → q∈near (D.mate p))
    (cover : T⊆P.biUnion H) (fewer : P.card<J.card) :
    4*T.card+D.diagonal.card+2≤edges T M+4*J.card+2*P.card := by
  classical
  let n (s):=(D.group s).card
  let extra (s):=(H s).card-n s
  let cost (s):=n s*(n s-1)
  have cut:=D.weightedHolders H sub inside nz force
  change (∑s∈J,cost s)+D.diagonal.card+(∑s∈J,n s*extra s)≤edges T M at cut
  have pts : (∑s∈J,n s)=T.card:=D.groupSum
  have demand:=(Finset.card_le_card cover).trans Finset.card_biUnion_le
  have sum : (∑s∈P,(H s).card)=(∑s∈P,n s)+(∑s∈P,extra s):=by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro s _
    have le:=Finset.card_le_card (sub s); dsimp [n,extra]; omega
  have mono : (∑s∈P,extra s)≤∑s∈J,extra s:=Finset.sum_le_sum_of_subset pj
  have cards:=Finset.card_sdiff_add_card_eq_card pj
  have sp:=Finset.sum_sdiff (f:=n) pj
  have sc:=Finset.sum_sdiff (f:=cost) pj
  have base (s) : 2*n s≤cost s+2 ∧ 4*n s≤cost s+6 ∧ 2*n s≤cost s+n s+1 ∧ 4*n s≤cost s+n s+4 := by
    have le : n s≤3:=D.groupCapThree s
    unfold cost; generalize n s=v at le ⊢; interval_cases v <;> decide
  have a:=Finset.sum_le_sum (s:=P) (fun s _ => (base s).1)
  have b:=Finset.sum_le_sum (s:=P) (fun s _ => (base s).2.1)
  have c:=Finset.sum_le_sum (s:=J \ P) (fun s _ => (base s).2.2.1)
  have d:=Finset.sum_le_sum (s:=J \ P) (fun s _ => (base s).2.2.2)
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_one] at a b c d
  have nz' (s) (sm : s∈J) : 0<n s:=Finset.card_pos.mpr (nz s sm)
  have bound (v : Nat) (ev : ∀s∈P,v≤n s) : v*(∑s∈P,extra s)≤∑s∈J,n s*extra s := by
    rw [Finset.mul_sum]; exact (Finset.sum_le_sum (fun s sm => Nat.mul_le_mul_right _ (ev s sm))).trans (Finset.sum_le_sum_of_subset pj)
  by_cases weak : ∃s∈P,n s=1
  · obtain ⟨s,sm,one⟩:=weak
    have gain:=Finset.sum_le_sum (s:=P) (fun i _ => (show 4*n i+(if i=s then 2 else 0)≤cost i+6 by
      by_cases h : i=s
      · subst i; simp [one,cost]
      · simp only [if_neg h,Nat.add_zero]; exact (base i).2.1))
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,smul_eq_mul,Finset.sum_ite_eq',sm,if_true] at gain
    have lo:=bound 1 (fun s sm => nz' s (pj sm)); omega
  · have two (s) (sm : s∈P) : 2≤n s := by
      have pos:=nz' s (pj sm); have ne : n s≠1:=fun eq => weak ⟨_,sm,eq⟩; omega
    have lo:=bound 2 two
    have non (s) : 4*n s+2≤cost s+2*n s+4:=by
      have le : n s≤3:=D.groupCapThree s
      unfold cost; generalize n s=v at le ⊢; interval_cases v <;> decide
    have gain:=Finset.sum_le_sum (s:=J \ P) (fun s _ => non s)
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,smul_eq_mul] at gain
    omega
end Cached8101.Cross.Packing
#print axioms Cached8101.Cross.Packing.visitorsGainTwo
