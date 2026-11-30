import PEqualNP.Research.L_meta_8101.L_meta_8101_P13SixTables
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12ClashCuts
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12SquareTables
namespace Cached8101.Cross.BlockBudget
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1600000
theorem sixCap0 {K f S c D} (C:State K f S c 6 10 10 2 2 0 D) (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (h:Below D Market6Z7X5Y4W2.D):False:=by
  have cnt: (activeMix K f c).card≤0:=(Finset.card_le_card (Finset.filter_subset _ _)).trans C.mixedSize.le
  exact byTightEnvelope C h e Deposit6A10.checked sixOutside (Deposit6A10.mono (7:Fin 8) (6:Fin 9)) (by decide) (actualFive K f c) cnt (by decide) (broadGrid (emptySound _ _ _ _)) Market6Z7X5Y4W2.coverage Market6Z7X5Y4W2N0M5.dominates Market6Z7X5Y4W2N0M5.pairs
theorem sixCap1 {K f S c D} (C:State K f S c 6 10 10 2 2 0 D) (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (h:Below D Market6Z4X5Y3W5.D):False:=by
  have cnt: (activeMix K f c).card≤0:=(Finset.card_le_card (Finset.filter_subset _ _)).trans C.mixedSize.le
  exact byTightEnvelope C h e Deposit6A10.checked sixOutside (Deposit6A10.mono (4:Fin 8) (8:Fin 9)) (by decide) (actualFive K f c) cnt (by decide) (broadGrid (emptySound _ _ _ _)) Market6Z4X5Y3W5.coverage Market6Z4X5Y3W5N0M5.dominates Market6Z4X5Y3W5N0M5.pairs
def sixLeft:List Caps:= [⟨4,4,4,3⟩,⟨4,5,5,1⟩,⟨5,3,4,3⟩,⟨5,4,3,3⟩,⟨6,3,3,3⟩]
def sixCover (D:Caps):Prop:=Below D Market6Z7X5Y4W2.D ∨ Below D.flip Market6Z7X5Y4W2.D ∨ Below D Market6Z4X5Y3W5.D ∨ Below D.flip Market6Z4X5Y3W5.D ∨ D=⟨5,3,3,4⟩ ∨ D∈sixLeft
instance (D):Decidable (sixCover D):=by unfold sixCover;infer_instance
theorem sixTwoState {K f S c D} (C:State K f S c 6 10 10 2 2 0 D) (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) : D∈sixLeft:=by
  have mem:=square15Coarse K C.owns C.prefers C.tight c C.leftSize C.rightSize e (by rw [C.pure,C.otherPure])
  rw [C.shared,C.pure,C.otherPure,C.allocation] at mem
  have rev:edges (core K.A K.B (!c)) (core K.A K.B (!(!c)))=15:=by simpa only [Bool.not_not,symmetric (core K.A K.B (!c)) (core K.A K.B c)] using e
  have stops (h:D=⟨5,3,3,4⟩):False:=cutScore K C.owns C.prefers c 1 C.shared C.pure C.otherPure C.mixedSize (C.allocation.trans h) (by decide +kernel)
  have picks:=of_decide_eq_true (List.all_eq_true.mp (show T1010K6P2Q2.leftOver.all (fun d=>decide (sixCover d))=true by decide +kernel) D mem)
  rcases picks with h|h|h|h|h|h
  · exact (sixCap0 C e h).elim
  · exact (sixCap0 C.flip rev h).elim
  · exact (sixCap1 C e h).elim
  · exact (sixCap1 C.flip rev h).elim
  · exact (stops h).elim
  · exact h

end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.sixTwoState
