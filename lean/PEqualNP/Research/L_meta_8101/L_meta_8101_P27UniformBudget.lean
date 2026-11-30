import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SectorUpper
namespace Cached8101.Cross.SectorEnergy
open SixCore (core)
attribute [local irreducible] core paired pureSigns labelsAll
set_option maxHeartbeats 1200000

private theorem costSlope (n : ℕ) (h : n ≤ 3) : cost n + 32*n ≤ 105 := by
  interval_cases n <;> decide
private theorem positiveSlope (n : ℕ) (pos : 0 < n) (h : n ≤ 3) : 2*cost n + 21*n ≤ 81 := by
  interval_cases n <;> decide

theorem general {K f c} (R : ProfileRoute K f c) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) :
    shoreWeight K c + 32 * (paired f).card ≤ 21 + 105 * (labelsAll K f c).card := by
  let J := labelsAll K f c
  have h := Finset.sum_le_sum (s := J) (fun s _ => costSlope (R.n s) (R.toPacking.groupCapThree s))
  have sum : (∑s∈J,R.n s) = (paired f).card := R.toPacking.groupSum.trans (taggedCount ho c)
  have u := upper R ho pref
  change shoreWeight K c ≤ 21 + ∑s∈J,cost (R.n s) at u
  rw [Finset.sum_add_distrib,←Finset.mul_sum,sum,Finset.sum_const,smul_eq_mul,Nat.mul_comm J.card] at h
  change shoreWeight K c + 32*(paired f).card ≤ 21+105*J.card
  omega

theorem positive {K f c} (R : ProfileRoute K f c) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (dense : 3 * (labelsAll K f c).card < (paired f).card + 3) :
    2*shoreWeight K c + 21 * (paired f).card ≤ 42 + 81 * (labelsAll K f c).card := by
  classical
  let J := labelsAll K f c
  have sum : (∑s∈J,R.n s) = (paired f).card := R.toPacking.groupSum.trans (taggedCount ho c)
  have all (s) (js : s∈J) : 0 < R.n s := by
    have er := Finset.sum_erase_add J R.n js
    have cnt := Finset.card_erase_add_one js
    have b := Finset.sum_le_sum (s := J.erase s) (fun i _ => R.toPacking.groupCapThree i)
    change (∑i∈J.erase s,R.n i) ≤ ∑_i∈J.erase s,3 at b
    simp only [Finset.sum_const,smul_eq_mul] at b
    change 3 * J.card < (paired f).card + 3 at dense
    omega
  have h := Finset.sum_le_sum (s := J) (fun s js => positiveSlope (R.n s) (all s js) (R.toPacking.groupCapThree s))
  have u := upper R ho pref
  change shoreWeight K c ≤ 21 + ∑s∈J,cost (R.n s) at u
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum,Finset.sum_const,smul_eq_mul,Nat.mul_comm J.card] at h
  change 2*shoreWeight K c+21*(paired f).card ≤ 42+81*J.card
  omega

theorem tenTen {K f c} (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (k : (paired f).card = 10) (a : (core K.A K.B c).card = 10) (b : (core K.A K.B (!c)).card = 10)
    (p : (pureSigns K f c).card = 4) (q : (pureSigns K f (!c)).card = 4) : False := by
  have jl := labelCount (c:=c) ho pref
  have jr := labelCount (c:=!c) ho pref
  simp only [Bool.not_not] at jr
  rw [k,q,b] at jl; rw [k,p,a] at jr
  have dl : (labelsAll K f c).card ≤ 4 := jl
  have dr : (labelsAll K f (!c)).card ≤ 4 := jr
  obtain ⟨R⟩ := getProfile K ho pref c
  obtain ⟨S⟩ := getProfile K ho pref (!c)
  have l := positive R ho pref (by omega)
  have r := positive S ho pref (by omega)
  have high := lower K c
  omega

theorem nineNine {K f c} (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (k : (paired f).card = 9) (a : (core K.A K.B c).card = 9) (b : (core K.A K.B (!c)).card = 9)
    (p : (pureSigns K f c).card = 3) (q : (pureSigns K f (!c)).card = 4) : False := by
  have jl := labelCount (c:=c) ho pref
  have jr := labelCount (c:=!c) ho pref
  simp only [Bool.not_not] at jr
  rw [k,q,b] at jl; rw [k,p,a] at jr
  have dl : (labelsAll K f c).card ≤ 3 := jl
  have dr : (labelsAll K f (!c)).card ≤ 4 := jr
  obtain ⟨R⟩ := getProfile K ho pref c
  obtain ⟨S⟩ := getProfile K ho pref (!c)
  have l := general R ho pref
  have r := general S ho pref
  have high := lower K c
  omega
end Cached8101.Cross.SectorEnergy
#print axioms Cached8101.Cross.SectorEnergy.tenTen
#print axioms Cached8101.Cross.SectorEnergy.nineNine
