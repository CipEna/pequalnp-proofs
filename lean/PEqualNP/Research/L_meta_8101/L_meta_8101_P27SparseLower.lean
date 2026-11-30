import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SectorUpper
namespace Cached8101.Cross.SparseEnergy
open SectorEnergy (incidences countEdges)
attribute [local irreducible] near vertices
set_option maxHeartbeats 2500000
def smallWeight (n : ℕ) : ℕ := if n = 0 then 0 else if n = 1 then 1 else if n = 2 then 3 else if n = 3 then 6 else if n = 4 then 9 else if n = 5 then 12 else if n = 6 then 16 else 5*n

def edgeLimit (a b : ℕ) := min (a*b) (min (5*a) (min (5*b) (min (a.choose 2 + b) (min (b.choose 2 + a) (min ((a.choose 2 + 3*b)/2) ((b.choose 2 + 3*a)/2))))))

private theorem slopes : ∀ a b : Fin 22, 2 * edgeLimit a.val b.val ≤ smallWeight a.val + smallWeight b.val := by decide +kernel
theorem localBudget {A B : Finset V} (ha : A.card ≤ 21) (hb : B.card ≤ 21) :
    2 * (incidences A B).card ≤ smallWeight A.card + smallWeight B.card := by
  have first : (incidences A B).card ≤ A.card * B.card :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_product _ _)
  have bound (X Y : Finset V) : edges X Y ≤ 5 * Y.card := by
    simpa only [edges, Finset.sum_const, smul_eq_mul, Nat.mul_comm Y.card] using
      (Finset.sum_le_sum (s := Y) (fun y _ => maxDegree X y))
  have other := bound B A
  rw [symmetric B A] at other
  have tang {X Y : Finset V} : 2*edges X Y ≤ X.card.choose 2+3*Y.card ∧ edges X Y ≤ X.card.choose 2+Y.card := by
    have h := tangents X Y
    have p : pairSum X Y ≤ X.card.choose 2 := pairs X Y
    omega
  obtain ⟨lab,eab⟩ := @tang A B
  obtain ⟨lba,eba⟩ := @tang B A
  rw [symmetric B A] at lba eba
  have signed : (incidences A B).card ≤ edgeLimit A.card B.card := by
    rw [countEdges] at first ⊢
    exact le_min first (le_min other (le_min (bound A B) (le_min eab (le_min eba (le_min (by omega) (by omega))))))
  exact (Nat.mul_le_mul_left 2 signed).trans (slopes ⟨A.card,by omega⟩ ⟨B.card,by omega⟩)

def shoreWeight (K : Candidate) (c : Bool) := ∑ s : OperandId 20, smallWeight (sector K c s).card

theorem lower (K : Candidate) (c : Bool) : 210 ≤ shoreWeight K c + shoreWeight K (!c) := by
  classical
  let P (s : OperandId 20) := incidences (sector K c s) (sector K (!c) (opp s))
  have sub : incidences (sameColor c) (sameColor (!c)) ⊆ Finset.univ.biUnion P := by
    intro p hp
    obtain ⟨mm,hit⟩ := Finset.mem_filter.mp hp
    obtain ⟨l,r⟩ := Finset.mem_product.mp mm
    obtain ⟨s,ps,qs⟩ := edgesBySigns K.edges (near_mem.mpr (near_mem.mp hit).symm)
    exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨mem_positions.mp ps,l⟩,Finset.mem_inter.mpr ⟨qs,r⟩⟩,hit⟩⟩
  have shore (d) : (sameColor d).card = 21 := (by decide : ∀e,(sameColor e).card = 21) d
  have cap (d s) : (sector K d s).card ≤ 21 := (Finset.card_le_card Finset.inter_subset_right).trans_eq (shore d)
  have demand := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  rw [countEdges, total (Finset.Subset.refl _), shore] at demand
  have each := Finset.sum_le_sum (s := (Finset.univ : Finset (OperandId 20))) (fun s _ => localBudget (cap c s) (cap (!c) (opp s)))
  change (∑ s : OperandId 20, 2*(P s).card) ≤ _ at each
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at each
  let flip : OperandId 20 ≃ OperandId 20 :=
    { toFun := opp
      invFun := opp
      left_inv := by rintro ⟨i,b⟩; cases b <;> rfl
      right_inv := by rintro ⟨i,b⟩; cases b <;> rfl }
  have perm := flip.sum_comp (fun t : OperandId 20 => smallWeight (sector K (!c) t).card)
  change (∑s : OperandId 20, smallWeight (sector K (!c) (opp s)).card) = shoreWeight K (!c) at perm
  rw [perm] at each
  change 2 * (∑s : OperandId 20, (P s).card) ≤ shoreWeight K c + shoreWeight K (!c) at each
  omega
end Cached8101.Cross.SparseEnergy
#print axioms Cached8101.Cross.SparseEnergy.lower
