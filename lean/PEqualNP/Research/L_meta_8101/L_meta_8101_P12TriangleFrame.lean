import PEqualNP.Research.L_meta_8101.L_meta_8101_P11PlaneGrid
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8SixSparse
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 850000
/-- The columns missing a given set of rows. -/
def exterior (P : Finset V) (c : Bool) := (sameColor (!c)).filter fun y=>degree P y=0

structure TriangleFrame (c : Bool) (P L : Finset V) : Prop where
  point : P⊆sameColor c
  line : L⊆sameColor (!c)
  sizeP : P.card=3
  sizeL : L.card=3
  twoP : ∀p∈P,degree L p=2
  twoL : ∀l∈L,degree P l=2

namespace TriangleFrame
variable {c P L} (F : TriangleFrame c P L)
include F
theorem flip : TriangleFrame (!c) L P:=⟨F.line,by simpa only [Bool.not_not] using F.point,F.sizeL,F.sizeP,F.twoL,F.twoP⟩
theorem outside {y : V} (yl : y∉L) : degree P y≤1:=by
  classical
  have le:=pairs P (insert y L)
  rw [Finset.sum_insert yl,Finset.sum_congr rfl (fun l lm=>congrArg (fun n:Nat=>n.choose 2) (F.twoL l lm)),
    Finset.sum_const,smul_eq_mul,F.sizeL,F.sizeP] at le
  have all : ∀d:Fin 6,d.val.choose 2+3*Nat.choose 2 2≤Nat.choose 3 2 → d.val≤1:=by decide
  exact all ⟨degree P y,Nat.lt_succ_of_le (maxDegree _ _)⟩ le

theorem classEquation {Z : Finset V} (sub : Z⊆sameColor (!c)) :
    edges P Z+(Z∩exterior P c).card=Z.card+(Z∩L).card:=by
  classical
  have one (y) (ym : y∈Z) : degree P y+(if y∈exterior P c then (1:Nat) else 0)=
      1+(if y∈L then (1:Nat) else 0):=by
    have eq : y∈exterior P c ↔ degree P y=0:=by simp only [exterior,Finset.mem_filter,sub ym,true_and]
    by_cases yl:y∈L
    · simp [eq,F.twoL y yl,yl]
    · have h:=F.outside yl
      by_cases zero:degree P y=0 <;> simp [eq,yl,zero] <;> omega
  have sm:=Finset.sum_congr rfl one
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_one,Finset.sum_boole] at sm
  simpa [edges,Finset.filter_mem_eq_inter] using sm

theorem exteriorSize : (exterior P c).card=9:=by
  have z:=F.classEquation (Finset.Subset.refl (sameColor (!c)))
  have ex : exterior P c⊆sameColor (!c):=Finset.filter_subset _ _
  rw [total F.point,F.sizeP,Finset.inter_eq_right.mpr ex,
    Finset.inter_eq_right.mpr F.line,F.sizeL,show (sameColor (!c)).card=21 from (by decide : ∀d,(sameColor d).card=21) _] at z
  omega

theorem exteriorDegree {q : V} (qc : color q=c) (out : q∉P) :
    degree (exterior P c) q=2+degree L q:=by
  have ns : near q⊆sameColor (!c):=fun _ ym=>mem_sameColor.mpr (qc ▸ boolOpposite (colorsDiffer (near_mem.mp ym)))
  have meet (p) (pm : p∈P) : degree (near q) p=1:=by
    have ne : p≠q:=fun e=>out (e ▸ pm)
    have eq:=intersections (near q) p
    have pos:=Finset.card_pos.mpr (planeMeet p q ne ((mem_sameColor.mp (F.point pm)).trans qc.symm))
    have small:=commonSmall p q ne; omega
  have mass : edges P (near q)=3:=by
    rw [symmetric]; unfold edges
    rw [Finset.sum_congr rfl meet,Finset.sum_const,smul_eq_mul,Nat.mul_one,F.sizeP]
  have eq:=F.classEquation ns
  rw [mass,nearFive,intersections,intersections] at eq
  omega
end TriangleFrame
end Cached8101.Cross
#print axioms Cached8101.Cross.TriangleFrame.exteriorDegree
