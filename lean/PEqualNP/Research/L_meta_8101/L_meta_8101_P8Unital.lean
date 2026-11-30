import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Reciprocal
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7UnitalPure
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 650000

/-- A nine-set meeting each line in one or three points has exactly
one tangent through each of its points, since 13 incidences lie on
the five lines through that point. -/
theorem oneTangent {A : Finset V} {c} (ap : A⊆sameColor c) (a : A.card=9)
    (profile : ∀y∈sameColor (!c),degree A y=1 ∨ degree A y=3) {p} (pm : p∈A) :
    ((near p).filter fun y => degree A y=1).card=1 := by
  classical
  have pc:=mem_sameColor.mp (ap pm)
  have point (y) (yp : y∈near p) : degree A y+2*(if degree A y=1 then 1 else 0)=3 := by
    have yc : color y=(!c) := by simpa only [pc] using boolOpposite (colorsDiffer (near_mem.mp yp))
    rcases profile y (mem_sameColor.mpr yc) with h|h <;> simp [h]
  have s:=Finset.sum_congr rfl point
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.card_filter,Finset.sum_const,smul_eq_mul,nearFive] at s
  have t:=throughPoint ap pc
  simp only [a,if_true,pm] at t
  change edges A (near p)+_=_ at s
  omega

theorem unitalCoreBudget (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B c).card=9)
    (profile : ∀y∈sameColor (!c),degree (core K.A K.B c) y=1 ∨ degree (core K.A K.B c) y=3)
    (high : frequency (core K.A K.B c) (core K.A K.B (!c)) 3≤1) :
    2*(paired f).card+2≤(core K.A K.B c).card+(core K.A K.B (!c)).card := by
  classical
  let A:=core K.A K.B c
  let B:=core K.A K.B (!c)
  let I:=tagged f c
  obtain ⟨C⟩:=tagsChart K ho c
  have left (i) (im : i∈I) : C.p i∈A := taggedInCore ho pref c (C.taggedP i im)
  have right (i) (im : i∈I) : C.m i∈B := taggedInCore ho pref (!c) (C.taggedM i im)
  have ap : A⊆sameColor c := fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have sep (i) (im : i∈I) : degree A (C.m i)=1 ∨ degree A (C.m i)=3 :=
    profile _ (Finset.mem_filter.mp (C.taggedM i im)).1
  let H (i : V) := degree A (C.m i)=3
  have one : ∀i∈I,∀j∈I,H i → H j → i=j := by
    intro i im j jm hi hj
    apply C.injM im jm
    exact Finset.card_le_one.mp (show (B.filter (fun y => degree A y=3)).card≤1 from high) _ (Finset.mem_filter.mpr ⟨right i im,hi⟩) _ (Finset.mem_filter.mpr ⟨right j jm,hj⟩)
  have ordinary (i) (im : i∈I) (nh : ¬H i) : C.light i := by
    have one:= (sep i im).resolve_right nh
    intro j jm k km ji ki
    apply C.injP jm km
    exact Finset.card_le_one.mp (show (A.filter fun x => x∈near (C.m i)).card≤1 from one.le) _
      (Finset.mem_filter.mpr ⟨left j jm,ji⟩) _ (Finset.mem_filter.mpr ⟨left k km,ki⟩)
  have row (i) (im : i∈I) (_ : H i) (j) (jm : j∈I) (k) (km : k∈I)
      (nj : ¬H j) (nk : ¬H k) (ij : C.arc i j) (ik : C.arc i k) : j=k := by
    have cap:=(oneTangent ap a profile (left i im)).le
    apply C.injM jm km
    exact Finset.card_le_one.mp cap _
      (Finset.mem_filter.mpr ⟨near_mem.mpr (near_mem.mp ij).symm,(sep j jm).resolve_right nj⟩) _
      (Finset.mem_filter.mpr ⟨near_mem.mpr (near_mem.mp ik).symm,(sep k km).resolve_right nk⟩)
  have count:=C.oneExceptional K ho pref H one ordinary row
  rw [taggedCount ho c] at count
  omega

/-- Regardless of the number of mixed labels, nine shared signs are
impossible at twelve crossings on the genuine nine-by-ten cores. -/
theorem twelveAtMostEight (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=10)
    (e : edges (core K.A K.B c) (core K.A K.B (!c))=12) : (paired f).card≤8 := by
  have ap : core K.A K.B c⊆sameColor c := fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have bp : core K.A K.B (!c)⊆sameColor (!c) := fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  obtain ⟨prof,one⟩:=twelvePencils ap bp a b e
  have cap:=unitalCoreBudget K ho pref a prof one.le
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.oneTangent
#print axioms Cached8101.Cross.unitalCoreBudget
#print axioms Cached8101.Cross.twelveAtMostEight
