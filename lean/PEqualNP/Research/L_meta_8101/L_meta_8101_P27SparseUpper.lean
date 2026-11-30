import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SparseLower
namespace Cached8101.Cross.SparseEnergy
attribute [local irreducible] near vertices
set_option maxHeartbeats 2000000

def cost (n : ℕ) := if n = 0 then 105 else if n = 1 then 16 else 6

private theorem cap (K : Candidate) (c : Bool) (s : OperandId 20) : (sector K c s).card ≤ 21 :=
  (Finset.card_le_card Finset.inter_subset_right).trans_eq ((by decide : ∀ d, (sameColor d).card = 21) c)

theorem smallLeOld (K : Candidate) (c : Bool) (s : OperandId 20) :
    smallWeight (sector K c s).card ≤ SectorEnergy.w (sector K c s).card :=
  (by decide +kernel : ∀ t : Fin 22,smallWeight t.val ≤ SectorEnergy.w t.val) ⟨(sector K c s).card,Nat.lt_succ_of_le (cap K c s)⟩

theorem smallLabel {K f c} (R : ProfileRoute K f c) (ho : ∀ v, Owns K.A K.B v (f v)) (s) :
    smallWeight (sector K c s).card ≤ cost (R.n s) := by
  have h : ∀ (t : Fin 22) (n : Fin 4), SectorEnergy.w t.val ≤ SectorEnergy.cost n.val → smallWeight t.val ≤ cost n.val := by decide +kernel
  exact h ⟨(sector K c s).card,Nat.lt_succ_of_le (cap K c s)⟩ ⟨R.n s,Nat.lt_succ_of_le (R.toPacking.groupCapThree s)⟩ (SectorEnergy.labelWeight R ho s)

theorem upper {K f c} (R : ProfileRoute K f c) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) :
    shoreWeight K c ≤ 21 + ∑s∈labelsAll K f c, cost (R.n s) := by
  classical
  let J := labelsAll K f c
  let O := ownerSides f c
  have each (s : OperandId 20) : smallWeight (sector K c s).card ≤
      (if s ∈ O then 1 else 0) + (if s ∈ J then cost (R.n s) else 0) := by
    by_cases sm : s ∈ J
    · rw [if_pos sm]; exact (smallLabel R ho s).trans (Nat.le_add_left _ _)
    · rw [if_neg sm,Nat.add_zero]; exact (smallLeOld K c s).trans (SectorEnergy.outside ho pref sm)
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (OperandId 20))) (fun s _ => each s)
  have ind (U : Finset (OperandId 20)) (F : OperandId 20 → ℕ) :
      (∑s, if s ∈ U then F s else 0) = ∑s∈U,F s := by
    rw [←Finset.sum_filter]; simp
  rw [Finset.sum_add_distrib,ind O (fun _ => 1),ind J,Finset.sum_const,smul_eq_mul,Nat.mul_one] at h
  change shoreWeight K c ≤ (ownerSides f c).card + ∑s∈J,cost (R.n s) at h
  simpa only [ownerCount ho] using h

end Cached8101.Cross.SparseEnergy
#print axioms Cached8101.Cross.SparseEnergy.upper
