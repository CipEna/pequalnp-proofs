import PEqualNP.Research.L_meta_8101.L_meta_8101_P27GlobalTenCut
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SquareCutK6P1Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SquareCutK8P2Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SquareCutK9P3Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SparseBudget
import PEqualNP.Research.L_meta_8101.L_meta_8101_ExactP23ElevenBeyondSixteen
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenClosed
namespace Cached8101.ExactP27TenBeyondSixteen
def archived : Prop :=
  have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]; ∀ (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))), x2 = (20 : ℕ) → (∀ (x6 : Fin x2), Disjoint (x3 x6) (x4 x6)) → (∀ (x7 : Fin (42 : ℕ)), {x8 : Fin x2 | x7 ∈ x3 x8 ∨ x7 ∈ x4 x8}.ncard ≤ (4 : ℕ)) → (∀ (x8 x9 : Fin (42 : ℕ)), ↑x8 < (21 : ℕ) → (21 : ℕ) ≤ ↑x9 → ¬x1.Adj x8 x9 → {x13 : Fin x2 | x8 ∈ x3 x13 ∨ x8 ∈ x4 x13 ∨ x9 ∈ x3 x13 ∨ x9 ∈ x4 x13}.ncard ≤ (6 : ℕ)) → (∀ (x9 : Finset (Fin (42 : ℕ))), (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → x10 ∈ x9 ∨ x11 ∈ x9) → (∀ x11 ⊆ x9, (∀ (x13 x14 : Fin (42 : ℕ)), x1.Adj x13 x14 → x13 ∈ x11 ∨ x14 ∈ x11) → x9 ⊆ x11) → ∃ (x12 : Finset (Fin x2)) (x13 : Finset (Fin x2)), Disjoint x12 x13 ∧ x12.biUnion x3 ∪ x13.biUnion x4 = x9) → (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → ∃ (x13 : Fin x2), x10 ∈ x3 x13 ∧ x11 ∈ x4 x13 ∨ x11 ∈ x3 x13 ∧ x10 ∈ x4 x13) → False
example : archived = CachedTarget := rfl
open Cross Cross.BlockBudget
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns paired actual
set_option maxHeartbeats 1500000





open Cross.BlockBudget.Front21
abbrev extra:=_root_.Cached8101.Cross.BlockBudget.Front21.P22SignedInventory.extra
abbrev lowClass:=_root_.Cached8101.Cross.BlockBudget.Front21.P22SignedInventory.lowClass
def Residual (K : Candidate) (f : V → OperandId 20) (S : Finset V) : Prop :=
  ExactP23ElevenBeyondSixteen.Residual K f S ∧ P27SevenTenClosed.constraint K
theorem fromArchive : archived ↔ ¬∃ (K : Candidate) (f : V → OperandId 20) (S : Finset V), Residual K f S := by
  constructor
  · rintro goal ⟨K,_⟩; exact goal 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro no; apply ExactP23ElevenBeyondSixteen.fromArchive.mpr
    rintro ⟨K,f,S,hg⟩
    let prev:=hg.1.1.1.1.1.1
    obtain ⟨o,p,t⟩:=prev.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    exact no ⟨K,f,S,hg,P27SevenTenClosed.beyondSixteen o p t⟩
theorem eleven {K f S} (h : Residual K f S) {c} (a : (core K.A K.B c).card = 9)
    (b : (core K.A K.B (!c)).card = 11) : 17 ≤ edges (core K.A K.B c) (core K.A K.B (!c)) :=
  ExactP23ElevenBeyondSixteen.seventeen h.1 a b
theorem ten {K f S} (h : Residual K f S) {c} (a : (core K.A K.B c).card = 9)
    (b : (core K.A K.B (!c)).card = 10) : 17 ≤ edges (core K.A K.B c) (core K.A K.B (!c)) := by
  have old:ExactP18SixteenFloor.Residual K f S:=h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  exact lt_of_le_of_ne (old.2 c) (Ne.symm (h.2 c a b))
-- Additional signed consequences of the same residual.

theorem assignment {K f S} (h : Residual K f S) :
    (∀u,Owns K.A K.B u (f u)) ∧ PrefersSingles K.A K.B f ∧ Matching.TightSet K (paired f).card S := by
  let hg := h.1
  let prev:=hg.1.1.1.1.1.1
  obtain ⟨o,p,t⟩:=prev.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  exact ⟨o,p,t⟩
def allowed (k p q : Nat) : Prop := k ≠ 10 ∧ ¬(k=6 ∧ p=1 ∧ q=3) ∧ ¬(k=8 ∧ p=2 ∧ q=3) ∧ ¬(k=9 ∧ p=3 ∧ q=3)
instance (k p q : Nat) : Decidable (allowed k p q) := by unfold allowed; infer_instance
def squareFamilies (k : Nat) := (P21FamiliesFinalCompanion.win10x10 k).filter (fun pq => decide (allowed k pq.1 pq.2))
theorem familyCount : ((List.range 11).map (fun k => (squareFamilies k).length)).sum = 7 := by decide +kernel

theorem squareAtSixteen {K f S c} (h : Residual K f S) (a : (core K.A K.B c).card = 10) (b : (core K.A K.B (!c)).card=10)
    (e : edges (core K.A K.B c) (core K.A K.B (!c))=16) (order : (pureSigns K f c).card ≤ (pureSigns K f (!c)).card) :
    ((pureSigns K f c).card,(pureSigns K f (!c)).card) ∈ squareFamilies (paired f).card := by
  obtain ⟨o,p,t⟩ := assignment h
  have old := P21FamiliesFinalCompanion.prove10x10 o p t c a b e order
  apply List.mem_filter.mpr
  refine ⟨old,decide_eq_true ?_⟩
  unfold allowed
  exact ⟨fun hk => P27GlobalTenCut.tenSharedImpossible o p t hk a b e,fun ⟨hk,hp,hq⟩ => P27SquareCutK6P1Q3.excluded o p t hk a b e hp hq,fun ⟨hk,hp,hq⟩ => P27SquareCutK8P2Q3.excluded o p t hk a b e hp hq,fun ⟨hk,hp,hq⟩ => P27SquareCutK9P3Q3.excluded o p t hk a b e hp hq⟩

theorem anyCrossing {K f S} (h : Residual K f S) (c : Bool) :
    ((core K.A K.B c).card=10 → (core K.A K.B (!c)).card=10 → (paired f).card=10 → (pureSigns K f c).card=4 → (pureSigns K f (!c)).card=4 → False) ∧
    ((core K.A K.B c).card=9 → (core K.A K.B (!c)).card=9 → (paired f).card=9 → (pureSigns K f c).card=3 → (pureSigns K f (!c)).card=4 → False) := by
  obtain ⟨o,p,_⟩ := assignment h
  exact ⟨fun a b k u v => SectorEnergy.tenTen o p k a b u v,fun a b k u v => SectorEnergy.nineNine o p k a b u v⟩

theorem largerSquare {K f S} (h : Residual K f S) (c : Bool) :
    (core K.A K.B c).card=11 → (core K.A K.B (!c)).card=11 → (paired f).card=11 → (pureSigns K f c).card=4 → (pureSigns K f (!c)).card=5 → False := by
  obtain ⟨o,p,_⟩ := assignment h
  exact fun a b k u v => SparseEnergy.elevenEleven o p k a b u v
/-- Projection of the previous shared-count tests onto sorted core sizes. -/
def sizeProjection (a b : Nat) : Bool :=
  decide (a ≤ b) && (List.range 16).any (fun j => tenWindow (6+j) a b && tenWindow (6+j) b a)
def sizeCeiling (a : Nat) := if a=9 then 15 else if a=10 then 18 else if a=11 then 19 else 21

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem projectionTable : ∀ i j : Fin 13,
    sizeProjection (9+i.val) (9+j.val) = decide (i.val ≤ j.val ∧ 9+j.val ≤ sizeCeiling (9+i.val)) := by
  decide +kernel

set_option maxRecDepth 12000 in
theorem projectionCount :
    ((List.range 13).map (fun i => ((List.range 13).filter (fun j => decide (i ≤ j ∧ 9+j ≤ sizeCeiling (9+i)))).length)).sum = 80 := by
  decide +kernel

def atSeventeen : List (Nat × Nat) := [(9,9),(9,10),(9,11),(9,12),(10,10),(10,11)]

theorem seventeenSizeGrid : ∀ i j : Fin 13, i.val ≤ j.val →
    (Density.atSize (9+i.val) (9+j.val)).floor ≤ 17 → (9+i.val,9+j.val) ∈ atSeventeen := by
  decide +kernel

theorem seventeenSizes {K f S c} (h : Residual K f S)
    (ord : (core K.A K.B c).card ≤ (core K.A K.B (!c)).card)
    (eq : edges (core K.A K.B c) (core K.A K.B (!c))=17) :
    ((core K.A K.B c).card,(core K.A K.B (!c)).card) ∈ atSeventeen := by
  obtain ⟨o,p,t⟩ := assignment h
  let A := core K.A K.B c
  let B := core K.A K.B (!c)
  have a : 9 ≤ A.card := coreNineFloor K o p t c
  have b : 9 ≤ B.card := coreNineFloor K o p t (!c)
  have ap : A ⊆ sameColor c := fun _ hm => mem_sameColor.mpr (SixCore.coreMem.mp hm).1
  have bp : B ⊆ sameColor (!c) := fun _ hm => mem_sameColor.mpr (SixCore.coreMem.mp hm).1
  have ca := Finset.card_le_card ap
  have cb := Finset.card_le_card bp
  rw [show (sameColor c).card=21 from (by decide : ∀d,(sameColor d).card=21) c] at ca
  rw [show (sameColor (!c)).card=21 from (by decide : ∀d,(sameColor d).card=21) (!c)] at cb
  have l := Density.lower ap bp a b
  change edges A B=17 at eq; rw [eq] at l
  change A.card ≤ B.card at ord
  have g := seventeenSizeGrid ⟨A.card-9,by omega⟩ ⟨B.card-9,by omega⟩
  change A.card-9 ≤ B.card-9 → (Density.atSize (9+(A.card-9)) (9+(B.card-9))).floor ≤ 17 →
    (9+(A.card-9),9+(B.card-9)) ∈ atSeventeen at g
  rw [show 9+(A.card-9)=A.card by omega,show 9+(B.card-9)=B.card by omega] at g
  exact g (by omega) l

theorem squareOnlyAtSixteen {K f S c} (h : Residual K f S)
    (eq : edges (core K.A K.B c) (core K.A K.B (!c))=16) :
    (core K.A K.B c).card=10 ∧ (core K.A K.B (!c)).card=10 := by
  obtain ⟨o,p,t⟩ := assignment h
  have old : ExactP20SquareFloor.Residual K f S := h.1.1.1.1.1.1.1
  have first (d : Bool) (e : edges (core K.A K.B d) (core K.A K.B (!d))=16) :
      (core K.A K.B d).card ≠ 9 := by
    intro a
    have shape := Fringe18.equalitySizes o p t d e
    rw [a] at shape
    have casesB : ∀ b ∈ List.range 22, (9,b) ∈ Fringe18.sizeShapes → b=9 ∨ b=10 ∨ b=11 := by decide +kernel
    have cap := Finset.card_le_card (show core K.A K.B (!d) ⊆ sameColor (!d) from fun _ hm => mem_sameColor.mpr (SixCore.coreMem.mp hm).1)
    rw [show (sameColor (!d)).card=21 from (by decide : ∀s,(sameColor s).card=21) (!d)] at cap
    rcases casesB (core K.A K.B (!d)).card (List.mem_range.mpr (by omega)) shape with b|b|b
    · have lo := ExactP20SquareFloor.squareFloor old d a b; omega
    · have lo := ten h a b; omega
    · have lo := eleven h a b; omega
  have L := first c eq
  have R := first (!c) (by simpa only [Bool.not_not,symmetric (core K.A K.B (!c)) (core K.A K.B c)] using eq)
  have result : ∀ w ∈ Fringe18.sizeShapes, w.1 ≠ 9 → w.2 ≠ 9 → w.1=10 ∧ w.2=10 := by decide +kernel
  exact result _ (Fringe18.equalitySizes o p t c eq) L R

end Cached8101.ExactP27TenBeyondSixteen
#print axioms Cached8101.ExactP27TenBeyondSixteen.fromArchive
#print axioms Cached8101.ExactP27TenBeyondSixteen.ten
#print axioms Cached8101.ExactP27TenBeyondSixteen.eleven
#print axioms Cached8101.ExactP27TenBeyondSixteen.squareAtSixteen
#print axioms Cached8101.ExactP27TenBeyondSixteen.anyCrossing
#print axioms Cached8101.ExactP27TenBeyondSixteen.projectionTable
#print axioms Cached8101.ExactP27TenBeyondSixteen.projectionCount
#print axioms Cached8101.ExactP27TenBeyondSixteen.seventeenSizes
#print axioms Cached8101.ExactP27TenBeyondSixteen.squareOnlyAtSixteen
#print axioms Cached8101.ExactP27TenBeyondSixteen.largerSquare
