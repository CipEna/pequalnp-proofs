import PEqualNP.Research.L_meta_8101.L_meta_8101_P7PlaneMoments
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7TaggedCross
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 600000
/-- Sum over the five lines through x. Every other point of the chosen
shore lies on exactly one of the five lines. -/
theorem throughPoint {A : Finset V} {c x} (ap : A⊆sameColor c) (xc : color x=c) :
    edges A (near x)=A.card+(if x∈A then 4 else 0) := by
  classical
  have eq (p) (pm : p∈A) : degree (near x) p=1+(if p=x then 4 else 0) := by
    rw [←intersections]
    by_cases px : p=x
    · subst p; simp [nearFive]
    · have pos := Finset.card_pos.mpr (planeMeet p x px ((mem_sameColor.mp (ap pm)).trans xc.symm))
      have upper := commonSmall p x px
      rw [if_neg px]; omega
  rw [symmetric,edges,Finset.sum_congr rfl eq,Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq',Finset.sum_ite_eq]

def evenLines (A : Finset V) (c : Bool) := (sameColor (!c)).filter fun y => Even (degree A y)

/-- For any odd set of points, its even-degree lines either vanish or
form a set of at least six. No orbit enumeration is required. -/
theorem evenLineGap {A : Finset V} {c} (ap : A⊆sameColor c) (odd : Odd A.card) :
    evenLines A c=∅ ∨ 6≤(evenLines A c).card := by
  classical
  let E:=evenLines A c
  by_cases emp : E=∅
  · exact .inl emp
  right
  obtain ⟨y,ym⟩ := Finset.nonempty_iff_ne_empty.mpr emp
  have ye : y∈sameColor (!c) ∧ Even (degree A y) := Finset.mem_filter.mp ym
  let C:=(E.erase y).biUnion fun z => near y ∩ near z
  have bound : C.card≤(E.erase y).card*1 := Finset.card_biUnion_le_card_mul _ _ 1
    (fun z zm => commonSmall y z (Finset.mem_erase.mp zm).1.symm)
  have es := Finset.card_erase_add_one ym
  change 6≤E.card
  by_contra! low
  have fail : ¬near y⊆C := fun sub => by have h := Finset.card_le_card sub; rw [nearFive] at h; omega
  obtain ⟨x,xy,out⟩ := Finset.not_subset.mp fail
  have yc := mem_sameColor.mp ye.1
  have xc : color x=c := by
    have opp := boolOpposite (colorsDiffer (near_mem.mp xy))
    simpa only [yc,Bool.not_not] using opp
  have yx : y∈near x := near_mem.mpr (near_mem.mp xy).symm
  have eq : (near x).filter (fun z => Odd (degree A z))=(near x).erase y := by
    ext z
    constructor
    · intro h; obtain ⟨zx,zo⟩ := Finset.mem_filter.mp h
      exact Finset.mem_erase.mpr ⟨fun e => (Nat.not_even_iff_odd.mpr zo) (e ▸ ye.2),zx⟩
    · intro h; obtain ⟨zy,zx⟩ := Finset.mem_erase.mp h
      refine Finset.mem_filter.mpr ⟨zx,Nat.not_even_iff_odd.mp (fun ze => ?_)⟩
      have zc : color z=(!c) := by simpa only [xc] using boolOpposite (colorsDiffer (near_mem.mp zx))
      have zm : z∈E := Finset.mem_filter.mpr ⟨mem_sameColor.mpr zc,ze⟩
      exact out (Finset.mem_biUnion.mpr ⟨z,Finset.mem_erase.mpr ⟨zy,zm⟩,Finset.mem_inter.mpr ⟨xy,near_mem.mpr (near_mem.mp zx).symm⟩⟩)
  have erase := Finset.card_erase_add_one yx
  rw [nearFive] at erase
  have ident : ∀d : Fin 6,d.val=2*(d.val/2)+(if Odd d.val then 1 else 0) := by decide
  have point (z) (_ : z∈near x) := ident ⟨degree A z,Nat.lt_succ_of_le (maxDegree A z)⟩
  have sum := Finset.sum_congr rfl point
  change edges A (near x)=_ at sum
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.card_filter,eq,throughPoint ap xc] at sum
  obtain ⟨n,parity⟩ := odd
  split at sum <;> omega
end Cached8101.Cross
#print axioms Cached8101.Cross.evenLineGap

