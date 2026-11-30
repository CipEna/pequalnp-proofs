import PEqualNP.Research.L_meta_8101.L_meta_8101_P7CrossMoments
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 550000
def indexCarriers (K : Candidate) (X : Finset V) (i : Fin 20) := X.filter fun p => i∈support K.A K.B p
theorem sumIntersections (K : Candidate) (X Y : Finset V) :
    ∑l∈Y,∑p∈X,(support K.A K.B p ∩ support K.A K.B l).card =
    ∑i,(indexCarriers K X i).card*(indexCarriers K Y i).card := by
  classical
  let S:=support K.A K.B
  let hit (p : V) (i : Fin 20) := if i∈S p then 1 else 0
  have expand (p l : V) : (S p∩S l).card=∑i,hit p i*hit l i := by
    have eq : S p∩S l=Finset.univ.filter (fun i => i∈S p ∧ i∈S l):=by ext i; simp
    rw [eq,Finset.card_filter]
    exact Finset.sum_congr rfl (fun i _ => by by_cases a : i∈S p <;> by_cases b : i∈S l <;> simp [hit,a,b])
  have count (Z : Finset V) (i) : ∑p∈Z,hit p i=(indexCarriers K Z i).card:=by rw [indexCarriers,Finset.card_filter]
  change (∑l∈Y,∑p∈X,(S p∩S l).card)=_
  simp_rw [expand]
  calc
    _ = ∑l∈Y,∑i,∑p∈X,hit p i*hit l i:=Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑i,∑l∈Y,∑p∈X,hit p i*hit l i:=Finset.sum_comm
    _ = _ := by simp_rw [←Finset.sum_mul,←Finset.mul_sum,count]

/-- Each full-width point needs two shared indices at a nonneighbor of
width four and one at a neighbor. A width-three line needs one at every
point. The right side counts index multiplicity exactly. -/
theorem widthMass (K : Candidate) {X Y : Finset V} {c}
    (xc : X⊆sameColor c) (yc : Y⊆sameColor (!c))
    (wide : ∀p∈X,(support K.A K.B p).card=4)
    (high : ∀l∈Y,3≤(support K.A K.B l).card) :
    X.card*(∑l∈Y,((support K.A K.B l).card-2)) ≤
    (∑i,(indexCarriers K X i).card*(indexCarriers K Y i).card)+
    ∑l∈Y,((support K.A K.B l).card-3)*degree X l := by
  classical
  let S:=support K.A K.B
  have per (l) (lm : l∈Y) (p) (pm : p∈X) :
      (S l).card-2≤(S p∩S l).card+((S l).card-3)*(if p∈near l then 1 else 0) := by
    have sep : color p≠color l:=fun eq => negFlip c ((mem_sameColor.mp (yc lm)).symm.trans (eq.symm.trans (mem_sameColor.mp (xc pm))))
    have z:=highOverlap K.edges K.unionWidth sep (wide p pm) (high l lm)
    change 1≤(S p∩S l).card ∧ (¬plane.Adj p l → (S l).card-2≤(S p∩S l).card) at z
    have w : 3≤(S l).card:=high l lm
    by_cases h : p∈near l
    · rw [if_pos h,Nat.mul_one]; omega
    · rw [if_neg h,Nat.mul_zero,Nat.add_zero]
      exact z.2 (fun a => h (near_mem.mpr a.symm))
  have line (l) (lm : l∈Y) : X.card*((S l).card-2)≤(∑p∈X,(S p∩S l).card)+((S l).card-3)*degree X l := by
    have h:=Finset.sum_le_sum (per l lm)
    rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.card_filter] at h
    exact h
  have all:=Finset.sum_le_sum line
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at all
  change _≤(∑l∈Y,∑p∈X,(support K.A K.B p∩support K.A K.B l).card)+_ at all
  rw [sumIntersections] at all
  exact all
end Cached8101.Cross
#print axioms Cached8101.Cross.widthMass

