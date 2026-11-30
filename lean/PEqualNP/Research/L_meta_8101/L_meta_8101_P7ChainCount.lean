import PEqualNP.Defs
namespace Cached8101.Cross
def classOf (x : Fin 3→Bool) : Fin 3 :=
  if x 0 then (if x 1 || !(x 2) then 0 else 2) else (if x 1 then 1 else if x 2 then 2 else 0)
def weight (x : Fin 3→Bool) : Nat := (x 0).toNat+(x 1).toNat+(x 2).toNat
theorem chainOrder : ∀x y : Fin 3→Bool,classOf x=classOf y → weight x≤weight y → ∀i,x i=true → y i=true := by decide

theorem chainCard {α : Type} [DecidableEq α] (T : Finset α) (sig : α→Fin 3→Bool)
    (n : Nat) (limit : ∀p∈T,∀Y⊆T,(∀q∈Y,∀i,sig p i=true → sig q i=true) → Y.card≤n) :
    T.card≤3*n := by
  classical
  let H (i : Fin 3) := T.filter (fun p => classOf (sig p)=i)
  have data {i : Fin 3} {p : α} (h : p∈H i) : p∈T ∧ classOf (sig p)=i := Finset.mem_filter.mp h
  have bound (i) (_ : i∈(Finset.univ : Finset (Fin 3))) : (H i).card≤n := by
    by_cases non : (H i).Nonempty
    · obtain ⟨p,pm,le⟩ := Finset.exists_min_image (H i) (fun p => weight (sig p)) non
      exact limit p (data pm).1 (H i) (fun _ h => (data h).1)
        (fun q qm => chainOrder (sig p) (sig q) ((data pm).2.trans (data qm).2.symm) (le q qm))
    · rw [Finset.not_nonempty_iff_eq_empty.mp non]; exact Nat.zero_le _
  have cover : T⊆Finset.univ.biUnion H := fun p pm => Finset.mem_biUnion.mpr ⟨classOf (sig p),Finset.mem_univ _,Finset.mem_filter.mpr ⟨pm,rfl⟩⟩
  have sum := (Finset.card_le_card cover).trans (Finset.card_biUnion_le_card_mul Finset.univ H n bound)
  simpa only [Finset.card_univ,Fintype.card_fin] using sum
end Cached8101.Cross
#print axioms Cached8101.Cross.chainCard
