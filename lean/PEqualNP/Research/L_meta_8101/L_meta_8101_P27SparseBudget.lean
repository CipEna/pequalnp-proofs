import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SparseUpper
namespace Cached8101.Cross.SparseEnergy
open SixCore (core)
attribute [local irreducible] core paired pureSigns labelsAll
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

def bestWith (price : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, k => (Finset.range 4).sup (fun i => if i ≤ k ∧ k ≤ 3*n + i then price i + bestWith price n (k-i) else 0)

abbrev best := bestWith cost

theorem bestBounds (price : ℕ → ℕ) {α : Type*} (J : Finset α) (g : α → ℕ) (cap : ∀ s, g s ≤ 3) :
    (∑s∈J,price (g s)) ≤ bestWith price J.card (∑s∈J,g s) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [bestWith]
  | @insert s J hs ih =>
    simp only [Finset.sum_insert hs,Finset.card_insert_of_notMem hs,bestWith]
    apply Finset.le_sup_of_le (b:=g s) (Finset.mem_range.mpr (by have h := cap s; omega))
    have parent := Finset.sum_le_sum (s:=J) (fun i _ => cap i)
    simp only [Finset.sum_const,smul_eq_mul] at parent
    rw [if_pos (by omega)]
    exact Nat.add_le_add_left (by simpa only [Nat.add_sub_cancel_left] using ih) _

theorem benefit {K f c} (R : ProfileRoute K f c) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) :
    shoreWeight K c ≤ 21 + best (labelsAll K f c).card (paired f).card := by
  have h := bestBounds cost (labelsAll K f c) R.n R.toPacking.groupCapThree
  have count : (∑s∈labelsAll K f c,R.n s) = (paired f).card := R.toPacking.groupSum.trans (taggedCount ho c)
  rw [count] at h
  exact (upper R ho pref).trans (Nat.add_le_add_left h 21)

theorem needed {K f} (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c : Bool) :
    210 ≤ 42 + best (labelsAll K f c).card (paired f).card + best (labelsAll K f (!c)).card (paired f).card := by
  obtain ⟨R⟩ := getProfile K ho pref c
  obtain ⟨S⟩ := getProfile K ho pref (!c)
  have l := benefit R ho pref
  have r := benefit S ho pref
  have h := lower K c
  omega

theorem fromTable {K f c a b k p q} (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (hk : (paired f).card = k) (hA : (core K.A K.B c).card = a) (hB : (core K.A K.B (!c)).card = b)
    (hp : (pureSigns K f c).card = p) (hq : (pureSigns K f (!c)).card = q)
    (table : ∀ (i : Fin ((k-2-q+(b-k))+1)) (j : Fin ((k-2-p+(a-k))+1)), 42 + best i.val k + best j.val k < 210) : False := by
  have L := SectorEnergy.labelCount (c:=c) ho pref
  have R := SectorEnergy.labelCount (c:=!c) ho pref
  rw [hk,hB,hq] at L
  simp only [Bool.not_not] at R
  rw [hk,hA,hp] at R
  have allowed := needed ho pref c
  rw [hk] at allowed
  exact (Nat.not_lt_of_ge allowed) (table ⟨(labelsAll K f c).card,Nat.lt_succ_of_le L⟩ ⟨(labelsAll K f (!c)).card,Nat.lt_succ_of_le R⟩)

theorem threeBounds :
    (∀ (i j : Fin 5),42+best i.val 10+best j.val 10 ≤ 110) ∧
    (∀ (i : Fin 4) (j : Fin 5),42+best i.val 9+best j.val 9 ≤ 183) ∧
    (∀ (i : Fin 5) (j : Fin 6),42+best i.val 11+best j.val 11 ≤ 195) := by decide +kernel

theorem elevenEleven {K f c} (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (k : (paired f).card = 11) (a : (core K.A K.B c).card = 11) (b : (core K.A K.B (!c)).card = 11)
    (p : (pureSigns K f c).card = 4) (q : (pureSigns K f (!c)).card = 5) : False :=
  fromTable ho pref k a b p q (fun i j => lt_of_le_of_lt (threeBounds.2.2 i j) (by decide))
end Cached8101.Cross.SparseEnergy
#print axioms Cached8101.Cross.SparseEnergy.needed
#print axioms Cached8101.Cross.SparseEnergy.elevenEleven
