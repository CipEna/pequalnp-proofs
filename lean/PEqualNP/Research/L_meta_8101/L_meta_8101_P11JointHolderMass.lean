import PEqualNP.Research.L_meta_8101.L_meta_8101_P11SpareCapacity
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ParityWindow
namespace Cached8101.Cross.FreeRoute
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 750000
variable {K : Candidate} {f : V→OperandId 20} {c : Bool} {R : ProfileRoute K f c} (F : FreeRoute K f c R)
/-- All holders forced onto the very same mate pencil, from both sign choices. -/
noncomputable def jointHolders (p : V) : Finset V :=
  ((core K.A K.B c∩vertices K.A K.B (R.toPacking.label p)) ∪
    (G K f c (F.label p)∪B K f c (F.label p))).erase p

theorem jointSubset (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {p} (pt : p∈tagged f c) :
    F.jointHolders p⊆(core K.A K.B c).filter fun q => q∈near (R.toPacking.mate p) := by
  intro q hit; obtain ⟨ne,hit⟩:=Finset.mem_erase.mp hit
  rcases Finset.mem_union.mp hit with primary|secondary
  · obtain ⟨qc,qs⟩:=Finset.mem_inter.mp primary
    exact Finset.mem_filter.mpr ⟨qc,R.localize p pt q (Finset.mem_inter.mpr ⟨qs,mem_sameColor.mpr (coreMem.mp qc).1⟩) ne⟩
  · have inside : q∈core K.A K.B c:=by
      rcases Finset.mem_union.mp secondary with a|b
      · exact taggedInCore ho pref c (Finset.mem_inter.mp (Finset.mem_sdiff.mp a).1).1
      · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp b).1).1).1
    exact Finset.mem_filter.mpr ⟨inside,F.forces ho pref (Finset.mem_filter.mpr ⟨pt,rfl⟩) secondary ne⟩

theorem jointMass (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (φ : Nat→Nat) (inc : Monotone φ) :
    (∑p∈tagged f c,φ (F.jointHolders p).card)≤∑m∈core K.A K.B (!c),φ (degree (core K.A K.B c) m) := by
  classical
  let A:=core K.A K.B c
  have bound (p) (pt : p∈tagged f c) : φ (F.jointHolders p).card≤φ (degree A (R.toPacking.mate p)):=
    inc (Finset.card_le_card (F.jointSubset ho pref pt))
  have total:=Finset.sum_le_sum bound
  have hit : (tagged f c).image R.toPacking.mate⊆core K.A K.B (!c):=
    (Finset.image_subset_iff.mpr R.toPacking.mates).trans (taggedInCore ho pref (!c))
  rw [←Finset.sum_image (f:=fun m => φ (degree A m)) R.toPacking.unique] at total
  exact total.trans (Finset.sum_le_sum_of_subset hit)
end Cached8101.Cross.FreeRoute
namespace Cached8101.Cross
set_option maxHeartbeats 650000
def excess (A B : Finset V) (i : Nat) := ∑y∈B,(degree A y-i)
theorem tailTangent {A B : Finset V} {c} (ap : A⊆sameColor c) (bp : B⊆sameColor (!c)) (j : Fin 6) :
    excess A B 2+edges A B+j.val*(5*A.card-edges A B) ≤
      A.card.choose 2+B.card+(21-B.card)*(j.val+1).choose 2 := by
  let Y:=sameColor (!c) \ B
  have per : ∀d : Fin 6,d.val-2+d.val≤d.val.choose 2+1:=by decide
  have sm:=Finset.sum_le_sum (s:=B) (fun v _ => per ⟨degree A v,Nat.lt_succ_of_le (maxDegree _ _)⟩)
  change (∑v∈B,((degree A v-2)+degree A v))≤∑v∈B,((degree A v).choose 2+1) at sm
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_one] at sm
  change excess A B 2+edges A B≤pairSum A B+B.card at sm
  have ep : edges A Y+edges A B=5*A.card:=(Finset.sum_sdiff bp).trans (total ap)
  have pp : pairSum A Y+pairSum A B=A.card.choose 2:=(Finset.sum_sdiff bp).trans (totalPairs ap)
  have sz : Y.card+B.card=21:=(Finset.card_sdiff_add_card_eq_card bp).trans ((by decide : ∀d,(sameColor d).card=21) _)
  have ext:=tangent A Y j
  rw [show 5*A.card-edges A B=edges A Y by omega,show 21-B.card=Y.card by omega,←pp]
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.FreeRoute.jointMass
#print axioms Cached8101.Cross.tailTangent
