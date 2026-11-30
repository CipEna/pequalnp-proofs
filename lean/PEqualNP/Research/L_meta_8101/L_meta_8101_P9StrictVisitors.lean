import PEqualNP.Research.L_meta_8101.L_meta_8101_P9Visitors
namespace Cached8101.Cross.Packing
attribute [local irreducible] near
variable {T M : Finset V} {J : Finset (OperandId 20)} (D : Packing T M J)
set_option maxHeartbeats 800000
theorem weightedHolders (H : OperandId 20→Finset V) (sub : ∀s,D.group s⊆H s)
    (inside : ∀s,H s⊆T) (nz : ∀s∈J,(D.group s).Nonempty)
    (force : ∀s,∀p∈D.group s,∀q∈H s,q≠p → q∈near (D.mate p)) :
    (∑s∈J,(D.group s).card*((D.group s).card-1))+D.diagonal.card+
      (∑s∈J,(D.group s).card*((H s).card-(D.group s).card))≤edges T M := by
  classical
  have map : (T : Set V).MapsTo D.label ↑J:=fun x xm => D.labels _ xm
  have bound (s) (sm : s∈J) : (D.group s).card*((D.group s).card-1)+(D.diagonalGroup s).card+(D.group s).card*((H s).card-(D.group s).card)≤∑p∈D.group s,degree T (D.mate p) := by
    let extra:=(H s).card-(D.group s).card
    have le:=Finset.card_le_card (sub s)
    have pos:=Finset.card_pos.mpr (nz s sm)
    have point (p) (pg : p∈D.group s) : (D.group s).card-1+(if p∈near (D.mate p) then 1 else 0)+extra≤degree T (D.mate p) := by
      have ph:=sub s pg
      split
      · rename_i diag
        have into : H s⊆T.filter (fun q => q∈near (D.mate p)) := fun q qh => Finset.mem_filter.mpr ⟨inside s qh,by
          by_cases eq : q=p
          · exact eq ▸ diag
          · exact force s p pg q qh eq⟩
        have cap:=Finset.card_le_card into; change (H s).card≤degree T (D.mate p) at cap
        dsimp [extra]; omega
      · have into : (H s).erase p⊆T.filter (fun q => q∈near (D.mate p)) := fun q h => by
          obtain ⟨ne,qh⟩:=Finset.mem_erase.mp h
          exact Finset.mem_filter.mpr ⟨inside s qh,force s p pg q qh ne⟩
        have cap:=Finset.card_le_card into; change ((H s).erase p).card≤degree T (D.mate p) at cap
        have eq:=Finset.card_erase_add_one ph; dsimp [extra]; omega
    have total:=Finset.sum_le_sum point
    simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.sum_boole,Nat.cast_id] at total
    exact total
  have whole:=Finset.sum_le_sum bound
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,D.diagonalSum] at whole
  unfold group at whole
  rw [Finset.sum_fiberwise_of_maps_to map] at whole
  have into : (∑p∈T,degree T (D.mate p))≤edges T M := by
    unfold edges; rw [←Finset.sum_image D.unique]
    exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr D.mates)
  exact whole.trans into
theorem strictVisitors (H : OperandId 20→Finset V) (P : Finset (OperandId 20)) (pj : P⊆J)
    (sub : ∀s,D.group s⊆H s) (inside : ∀s,H s⊆T) (nz : ∀s∈J,(D.group s).Nonempty)
    (force : ∀s,∀p∈D.group s,∀q∈H s,q≠p → q∈near (D.mate p))
    (cover : T⊆P.biUnion H) (fewer : P.card<J.card) :
    4*T.card+D.diagonal.card<edges T M+4*J.card+2*P.card := by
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
    have gain:=Finset.sum_lt_sum (fun i (_ : i∈P) => (base i).2.1) ⟨s,sm,by simp [cost,one]⟩
    simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at gain
    have lo:=bound 1 (fun s sm => nz' s (pj sm)); omega
  · have two (s) (sm : s∈P) : 2≤n s := by
      have pos:=nz' s (pj sm); have ne : n s≠1:=fun eq => weak ⟨_,sm,eq⟩; omega
    have lo:=bound 2 two
    have pos:=Finset.sum_le_sum (s:=J \ P) (fun s sm => (show 1≤n s from nz' s (Finset.mem_sdiff.mp sm).1))
    rw [Finset.sum_const,smul_eq_mul,Nat.mul_one] at pos
    omega
end Cached8101.Cross.Packing
#print axioms Cached8101.Cross.Packing.strictVisitors
