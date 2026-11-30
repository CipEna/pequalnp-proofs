import PEqualNP.Research.L_meta_8101.L_meta_8101_P7ChainCount
namespace Cached8101.Cross
/-- In a class totally ordered by the numeric key, the least two elements
lie below every other element in the class. -/
theorem noFour {α : Type} [DecidableEq α] (T : Finset α) (key : α→Nat)
    (bound : ∀p∈T,∀r∈T,p≠r → ∀Y⊆T,
      (∀q∈Y,q≠p ∧ q≠r ∧ key p≤key q ∧ key r≤key q) → Y.card≤1) : T.card≤3 := by
  classical
  by_contra! large
  obtain ⟨p,pm,hp⟩ := Finset.exists_min_image T key (Finset.card_pos.mp (by omega))
  have n := Finset.card_erase_add_one pm
  obtain ⟨r,rm,hr⟩ := Finset.exists_min_image (T.erase p) key (Finset.card_pos.mp (by omega))
  have nr := Finset.card_erase_add_one rm
  obtain ⟨rp,rt⟩ := Finset.mem_erase.mp rm
  have lim := bound p pm r rt rp.symm ((T.erase p).erase r) (fun _ h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2) (by
    intro q qm
    obtain ⟨qr,qt⟩ := Finset.mem_erase.mp qm
    obtain ⟨qp,mem⟩ := Finset.mem_erase.mp qt
    exact ⟨qp,qr,hp q mem,hr q qt⟩)
  omega

theorem classLimit : ∀x : Fin 3→Bool,∀j : Fin 4,0<j.val →
    (∀i : Fin 3,j.val≤ i.val → x i=false) → (classOf x).val<j.val := by decide

/-- Three ordered signatures per class. Only the first n bits are active. -/
theorem chainPacking {α : Type} [DecidableEq α] (T : Finset α) (sig : α→Fin 3→Bool)
    (n : Fin 4) (pos : 0<n.val) (unused : ∀p∈T,∀i : Fin 3,n.val≤ i.val → sig p i=false)
    (bound : ∀p∈T,∀r∈T,p≠r → ∀Y⊆T,
      (∀q∈Y,q≠p ∧ q≠r ∧ (∀i,sig p i=true → sig q i=true) ∧ (∀i,sig r i=true → sig q i=true)) → Y.card≤1) :
    T.card≤3*n.val := by
  classical
  let H (i : Nat) := T.filter fun p => (classOf (sig p)).val=i
  have data {i p} (h : p∈H i) : p∈T ∧ (classOf (sig p)).val=i := Finset.mem_filter.mp h
  have cap (i) (_ : i∈Finset.range n.val) : (H i).card≤3 := by
    apply noFour (H i) (fun p => weight (sig p))
    intro p pm r rm pr Y sub ordered
    apply bound p (data pm).1 r (data rm).1 pr Y (fun _ h => (data (sub h)).1)
    intro q qm
    obtain ⟨qp,qr,pq,rq⟩ := ordered q qm
    have cl := (data (sub qm)).2
    exact ⟨qp,qr,chainOrder _ _ (Fin.ext ((data pm).2.trans cl.symm)) pq,
      chainOrder _ _ (Fin.ext ((data rm).2.trans cl.symm)) rq⟩
  have cover : T⊆(Finset.range n.val).biUnion H := fun p pm =>
    Finset.mem_biUnion.mpr ⟨(classOf (sig p)).val,Finset.mem_range.mpr (classLimit _ n pos (unused p pm)),Finset.mem_filter.mpr ⟨pm,rfl⟩⟩
  have sum := (Finset.card_le_card cover).trans (Finset.card_biUnion_le_card_mul _ H 3 cap)
  simpa only [Finset.card_range,Nat.mul_comm 3] using sum
end Cached8101.Cross
#print axioms Cached8101.Cross.chainPacking

