import PEqualNP.Research.L_meta_8101.L_meta_8101_P27GlobalTenCut
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenClosed
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SquareCutK6P1Q1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SquareCutK6P1Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SquareCutK6P1Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SquareCutK7P2Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SquareCutK8P2Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SquareCutK8P2Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SquareCutK8P3Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SquareCutK9P3Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P28ExistingRowExclusions
import PEqualNP.Research.L_meta_8101.L_meta_8101_P28KnownRowsK6
import PEqualNP.Research.L_meta_8101.L_meta_8101_P28KnownRowsK7
namespace Cached8101.Cross.BlockBudget.Front21.P28VerifiedSquare
open SixCore (core)
set_option maxHeartbeats 1500000
attribute [local irreducible] core paired pureSigns actual
def allowed (k p q : Nat) : Prop := k ≠ 10 ∧ ¬(k=6 ∧ p=1 ∧ q=1) ∧ ¬(k=6 ∧ p=1 ∧ q=2) ∧ ¬(k=6 ∧ p=1 ∧ q=3) ∧ ¬(k=7 ∧ p=2 ∧ q=3) ∧ ¬(k=8 ∧ p=2 ∧ q=2) ∧ ¬(k=8 ∧ p=2 ∧ q=3) ∧ ¬(k=8 ∧ p=3 ∧ q=3) ∧ ¬(k=9 ∧ p=3 ∧ q=3)
instance (k p q : Nat) : Decidable (allowed k p q) := by unfold allowed; infer_instance
def eligible (k : Nat) := (P21FamiliesFinalCompanion.win10x10 k).filter (fun pq => decide (allowed k pq.1 pq.2))
theorem count : ((List.range 11).map (fun k => (eligible k).length)).sum = 2 := by decide +kernel
theorem counts {K f S c} (o : ∀u,Owns K.A K.B u (f u)) (p : PrefersSingles K.A K.B f) (t : Matching.TightSet K (paired f).card S)
    (a : (core K.A K.B c).card=10) (b : (core K.A K.B (!c)).card=10) (e : edges (core K.A K.B c) (core K.A K.B (!c))=16) (ord : (pureSigns K f c).card≤(pureSigns K f (!c)).card) :
    ((pureSigns K f c).card,(pureSigns K f (!c)).card) ∈ eligible (paired f).card := by
  refine List.mem_filter.mpr ⟨P21FamiliesFinalCompanion.prove10x10 o p t c a b e ord,decide_eq_true ?_⟩
  unfold allowed
  exact ⟨fun hk => P27GlobalTenCut.tenSharedImpossible o p t hk a b e,fun ⟨hk,hp,hq⟩ => P27SquareCutK6P1Q1.excluded o p t hk a b e hp hq,fun ⟨hk,hp,hq⟩ => P27SquareCutK6P1Q2.excluded o p t hk a b e hp hq,fun ⟨hk,hp,hq⟩ => P27SquareCutK6P1Q3.excluded o p t hk a b e hp hq,fun ⟨hk,hp,hq⟩ => P27SquareCutK7P2Q3.excluded o p t hk a b e hp hq,fun ⟨hk,hp,hq⟩ => P27SquareCutK8P2Q2.excluded o p t hk a b e hp hq,fun ⟨hk,hp,hq⟩ => P27SquareCutK8P2Q3.excluded o p t hk a b e hp hq,fun ⟨hk,hp,hq⟩ => P27SquareCutK8P3Q3.excluded o p t hk a b e hp hq,fun ⟨hk,hp,hq⟩ => P27SquareCutK9P3Q3.excluded o p t hk a b e hp hq⟩
def left6 := P28KnownRowsK6.rows.filter (fun w => decide (w ∉ P28ExistingRowExclusions.rows))
theorem num6 : left6.length=29 := by decide +kernel
theorem residual6 {K f S c} (o : ∀u,Owns K.A K.B u (f u)) (p : PrefersSingles K.A K.B f) (t : Matching.TightSet K (paired f).card S)
    (a : (core K.A K.B c).card=10) (b : (core K.A K.B (!c)).card=10) (e : edges (core K.A K.B c) (core K.A K.B (!c))=16) (hk : (paired f).card=6) (hp : (pureSigns K f c).card=2) (hq : (pureSigns K f (!c)).card=2) :
    actualRow K f c ∈ left6 := by
  exact List.mem_filter.mpr ⟨P28KnownRowsK6.covered o p t hk a b e hp hq,decide_eq_true (P28ExistingRowExclusions.excluded o p t a b e)⟩
def left7 := P28KnownRowsK7.rows.filter (fun w => decide (w ∉ P28ExistingRowExclusions.rows))
theorem num7 : left7.length=51 := by decide +kernel
theorem residual7 {K f S c} (o : ∀u,Owns K.A K.B u (f u)) (p : PrefersSingles K.A K.B f) (t : Matching.TightSet K (paired f).card S)
    (a : (core K.A K.B c).card=10) (b : (core K.A K.B (!c)).card=10) (e : edges (core K.A K.B c) (core K.A K.B (!c))=16) (hk : (paired f).card=7) (hp : (pureSigns K f c).card=2) (hq : (pureSigns K f (!c)).card=2) :
    actualRow K f c ∈ left7 := by
  exact List.mem_filter.mpr ⟨P28KnownRowsK7.covered o p t hk a b e hp hq,decide_eq_true (P28ExistingRowExclusions.excluded o p t a b e)⟩
def both6 := left6.filter (fun w => left6.any (fun v => decide (v.2.2.2.2 = w.2.2.2.2.flip)))
theorem countBoth6 : both6.length=26 := by decide +kernel
theorem bothOrientations6 {K f S c} (o : ∀u,Owns K.A K.B u (f u)) (p : PrefersSingles K.A K.B f) (t : Matching.TightSet K (paired f).card S)
    (a : (core K.A K.B c).card=10) (b : (core K.A K.B (!c)).card=10) (e : edges (core K.A K.B c) (core K.A K.B (!c))=16) (hk : (paired f).card=6) (hp : (pureSigns K f c).card=2) (hq : (pureSigns K f (!c)).card=2) :
    actualRow K f c ∈ both6 := by
  have L := residual6 o p t a b e hk hp hq
  have R := residual6 (c:=!c) o p t b (by simpa only [Bool.not_not] using a) (by simpa only [Bool.not_not,symmetric (core K.A K.B (!c)) (core K.A K.B c)] using e) hk hq (by simpa only [Bool.not_not] using hp)
  apply List.mem_filter.mpr
  refine ⟨L, List.any_eq_true.mpr ⟨actualRow K f (!c),R,decide_eq_true ?_⟩⟩
  change actual K f (!c)=(actual K f c).flip
  exact actualFlip K f c
def both7 := left7.filter (fun w => left7.any (fun v => decide (v.2.2.2.2 = w.2.2.2.2.flip)))
theorem countBoth7 : both7.length=50 := by decide +kernel
theorem bothOrientations7 {K f S c} (o : ∀u,Owns K.A K.B u (f u)) (p : PrefersSingles K.A K.B f) (t : Matching.TightSet K (paired f).card S)
    (a : (core K.A K.B c).card=10) (b : (core K.A K.B (!c)).card=10) (e : edges (core K.A K.B c) (core K.A K.B (!c))=16) (hk : (paired f).card=7) (hp : (pureSigns K f c).card=2) (hq : (pureSigns K f (!c)).card=2) :
    actualRow K f c ∈ both7 := by
  have L := residual7 o p t a b e hk hp hq
  have R := residual7 (c:=!c) o p t b (by simpa only [Bool.not_not] using a) (by simpa only [Bool.not_not,symmetric (core K.A K.B (!c)) (core K.A K.B c)] using e) hk hq (by simpa only [Bool.not_not] using hp)
  apply List.mem_filter.mpr
  refine ⟨L, List.any_eq_true.mpr ⟨actualRow K f (!c),R,decide_eq_true ?_⟩⟩
  change actual K f (!c)=(actual K f c).flip
  exact actualFlip K f c
end Cached8101.Cross.BlockBudget.Front21.P28VerifiedSquare
#print axioms Cached8101.Cross.BlockBudget.Front21.P28VerifiedSquare.counts
#print axioms Cached8101.Cross.BlockBudget.Front21.P28VerifiedSquare.residual6
#print axioms Cached8101.Cross.BlockBudget.Front21.P28VerifiedSquare.residual7
#print axioms Cached8101.Cross.BlockBudget.Front21.P28VerifiedSquare.bothOrientations6
#print axioms Cached8101.Cross.BlockBudget.Front21.P28VerifiedSquare.bothOrientations7
