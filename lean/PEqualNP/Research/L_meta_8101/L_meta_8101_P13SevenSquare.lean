import PEqualNP.Research.L_meta_8101.L_meta_8101_P13SevenTables0V0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13SevenTables0V3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13SevenTables1V0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13SevenTables1V3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13SevenTables1V6
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13SevenTables1V9
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13Envelope
namespace Cached8101.Cross.BlockBudget
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 2300000
theorem sev0cut0 {K f S c D} (C:State K f S c 7 10 10 2 2 1 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (h:Below D Market7Z11X5Y4W2.D) (cnt:(activeMix K f c).card≤0) :False:=by
  exact byEnvelope C h e Deposit7A9.checked sevenOutside9 (Deposit7A9.mono (11:Fin 16) (6:Fin 10)) (by decide) (actualFive K f c) cnt (by decide) (broadGrid (emptySound _ _ _ _)) Market7Z11X5Y4W2.coverage Market7Z11X5Y4W2N0M5.dominates Market7Z11X5Y4W2N0M5.pairs
theorem sev0cut1 {K f S c D} (C:State K f S c 7 10 10 2 2 1 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (h:Below D Market7Z9X3Y3W4.D) (cnt:(activeMix K f c).card≤0) :False:=by
  exact byEnvelope C h e Deposit7A10.checked sevenOutside10 (Deposit7A10.mono (9:Fin 16) (7:Fin 10)) (by decide) (actualFive K f c) cnt (by decide) (broadGrid (emptySound _ _ _ _)) Market7Z9X3Y3W4.coverage Market7Z9X3Y3W4N0M5.dominates Market7Z9X3Y3W4N0M5.pairs
theorem sev0cut2 {K f S c D} (C:State K f S c 7 10 10 2 2 1 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (h:Below D Market7Z12X4Y5W1.D) (cnt:(activeMix K f c).card≤0) :False:=by
  exact byEnvelope C h e Deposit7A8.checked sevenOutside8 (Deposit7A8.mono (12:Fin 16) (6:Fin 10)) (by decide) (actualFive K f c) cnt (by decide) (broadGrid (emptySound _ _ _ _)) Market7Z12X4Y5W1.coverage Market7Z12X4Y5W1N0M5.dominates Market7Z12X4Y5W1N0M5.pairs
theorem sev0cut3 {K f S c D} (C:State K f S c 7 10 10 2 2 1 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (h:Below D Market7Z12X1Y1W5.D) (cnt:(activeMix K f c).card≤0) :False:=by
  exact byEnvelope C h e Deposit7A10.checked sevenOutside10 (Deposit7A10.mono (12:Fin 16) (6:Fin 10)) (by decide) (actualFive K f c) cnt (by decide) (broadGrid (emptySound _ _ _ _)) Market7Z12X1Y1W5.coverage Market7Z12X1Y1W5N0M5.dominates Market7Z12X1Y1W5N0M5.pairs
def sevenBounds0 (D:Caps):Prop:=Below D Market7Z11X5Y4W2.D ∨ Below D Market7Z9X3Y3W4.D ∨ Below D Market7Z12X4Y5W1.D ∨ Below D Market7Z12X1Y1W5.D
instance (D):Decidable (sevenBounds0 D):=by unfold sevenBounds0;infer_instance
theorem sevenCoverage0 (D:Caps) (mem:D∈T1010K7P2Q2.leftOver):sevenBounds0 D:=of_decide_eq_true (List.all_eq_true.mp (show T1010K7P2Q2.leftOver.all (fun d=>decide (sevenBounds0 d))=true by decide +kernel) D mem)
theorem sevenInactive {K f S c D} (C:State K f S c 7 10 10 2 2 1 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (mem:D∈T1010K7P2Q2.leftOver) (cnt:(activeMix K f c).card≤0) :False:=by
  rcases sevenCoverage0 D mem with h|h|h|h
  · exact sev0cut0 C e h cnt
  · exact sev0cut1 C e h cnt
  · exact sev0cut2 C e h cnt
  · exact sev0cut3 C e h cnt
theorem sev1cut0 {K f S c D} (C:State K f S c 7 10 10 2 2 1 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (h:Below D Market7Z10X4Y1W3.D) (lim:Allowed K f c 1) :False:=by
  exact byEnvelope C h e Deposit7A10.checked sevenOutside10 (Deposit7A10.mono (10:Fin 16) (4:Fin 10)) (by decide) lim ((Finset.card_le_card (Finset.filter_subset _ _)).trans C.mixedSize.le) (by decide) (broadGrid (oneSound G7M1Y1.single (by decide : 1≤1))) Market7Z10X4Y1W3.coverage Market7Z10X4Y1W3N1M1.dominates Market7Z10X4Y1W3N1M1.pairs
theorem sev1cut1 {K f S c D} (C:State K f S c 7 10 10 2 2 1 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (h:Below D Market7Z7X5Y2W4.D) (lim:Allowed K f c 1) :False:=by
  exact byEnvelope C h e Deposit7A10.checked sevenOutside10 (Deposit7A10.mono (7:Fin 16) (6:Fin 10)) (by decide) lim ((Finset.card_le_card (Finset.filter_subset _ _)).trans C.mixedSize.le) (by decide) (broadGrid (oneSound G7M1Y2.single (by decide : 1≤1))) Market7Z7X5Y2W4.coverage Market7Z7X5Y2W4N1M1.dominates Market7Z7X5Y2W4N1M1.pairs
theorem sev1cut2 {K f S c D} (C:State K f S c 7 10 10 2 2 1 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (h:Below D Market7Z8X4Y3W1.D) (lim:Allowed K f c 1) :False:=by
  exact byEnvelope C h e Deposit7A8.checked sevenOutside8 (Deposit7A8.mono (8:Fin 16) (4:Fin 10)) (by decide) lim ((Finset.card_le_card (Finset.filter_subset _ _)).trans C.mixedSize.le) (by decide) (broadGrid (oneSound G7M1Y3.single (by decide : 1≤1))) Market7Z8X4Y3W1.coverage Market7Z8X4Y3W1N1M1.dominates Market7Z8X4Y3W1N1M1.pairs
theorem sev1cut3 {K f S c D} (C:State K f S c 7 10 10 2 2 1 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (h:Below D Market7Z6X5Y4W1.D) (lim:Allowed K f c 1) :False:=by
  exact byEnvelope C h e Deposit7A8.checked sevenOutside8 (Deposit7A8.mono (6:Fin 16) (5:Fin 10)) (by decide) lim ((Finset.card_le_card (Finset.filter_subset _ _)).trans C.mixedSize.le) (by decide) (broadGrid (oneSound G7M1Y4.single (by decide : 1≤1))) Market7Z6X5Y4W1.coverage Market7Z6X5Y4W1N1M1.dominates Market7Z6X5Y4W1N1M1.pairs
theorem sev1cut4 {K f S c D} (C:State K f S c 7 10 10 2 2 1 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (h:Below D Market7Z9X2Y1W5.D) (lim:Allowed K f c 1) :False:=by
  exact byEnvelope C h e Deposit7A10.checked sevenOutside10 (Deposit7A10.mono (9:Fin 16) (6:Fin 10)) (by decide) lim ((Finset.card_le_card (Finset.filter_subset _ _)).trans C.mixedSize.le) (by decide) (broadGrid (oneSound G7M1Y1.single (by decide : 1≤1))) Market7Z9X2Y1W5.coverage Market7Z9X2Y1W5N1M1.dominates Market7Z9X2Y1W5N1M1.pairs
theorem sev1cut5 {K f S c D} (C:State K f S c 7 10 10 2 2 1 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (h:Below D Market7Z7X4Y5W0.D) (lim:Allowed K f c 1) :False:=by
  exact byEnvelope C h e Deposit7A7.checked sevenOutside7 (Deposit7A7.mono (7:Fin 16) (5:Fin 10)) (by decide) lim ((Finset.card_le_card (Finset.filter_subset _ _)).trans C.mixedSize.le) (by decide) (broadGrid (oneSound G7M1Y5.single (by decide : 1≤1))) Market7Z7X4Y5W0.coverage Market7Z7X4Y5W0N1M1.dominates Market7Z7X4Y5W0N1M1.pairs
theorem sev1cut6 {K f S c D} (C:State K f S c 7 10 10 2 2 1 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (h:Below D Market7Z12X1Y2W1.D) (lim:Allowed K f c 1) :False:=by
  exact byEnvelope C h e Deposit7A8.checked sevenOutside8 (Deposit7A8.mono (12:Fin 16) (3:Fin 10)) (by decide) lim ((Finset.card_le_card (Finset.filter_subset _ _)).trans C.mixedSize.le) (by decide) (broadGrid (oneSound G7M1Y2.single (by decide : 1≤1))) Market7Z12X1Y2W1.coverage Market7Z12X1Y2W1N1M1.dominates Market7Z12X1Y2W1N1M1.pairs
theorem sev1cut7 {K f S c D} (C:State K f S c 7 10 10 2 2 1 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (h:Below D Market7Z9X3Y2W1.D) (lim:Allowed K f c 1) :False:=by
  exact byEnvelope C h e Deposit7A8.checked sevenOutside8 (Deposit7A8.mono (9:Fin 16) (3:Fin 10)) (by decide) lim ((Finset.card_le_card (Finset.filter_subset _ _)).trans C.mixedSize.le) (by decide) (broadGrid (oneSound G7M1Y2.single (by decide : 1≤1))) Market7Z9X3Y2W1.coverage Market7Z9X3Y2W1N1M1.dominates Market7Z9X3Y2W1N1M1.pairs
theorem sev1cut8 {K f S c D} (C:State K f S c 7 10 10 2 2 1 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (h:Below D Market7Z9X3Y3W0.D) (lim:Allowed K f c 1) :False:=by
  exact byEnvelope C h e Deposit7A7.checked sevenOutside7 (Deposit7A7.mono (9:Fin 16) (3:Fin 10)) (by decide) lim ((Finset.card_le_card (Finset.filter_subset _ _)).trans C.mixedSize.le) (by decide) (broadGrid (oneSound G7M1Y3.single (by decide : 1≤1))) Market7Z9X3Y3W0.coverage Market7Z9X3Y3W0N1M1.dominates Market7Z9X3Y3W0N1M1.pairs
theorem sev1cut9 {K f S c D} (C:State K f S c 7 10 10 2 2 1 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (h:Below D Market7Z11X1Y1W2.D) (lim:Allowed K f c 1) :False:=by
  exact byEnvelope C h e Deposit7A9.checked sevenOutside9 (Deposit7A9.mono (11:Fin 16) (3:Fin 10)) (by decide) lim ((Finset.card_le_card (Finset.filter_subset _ _)).trans C.mixedSize.le) (by decide) (broadGrid (oneSound G7M1Y1.single (by decide : 1≤1))) Market7Z11X1Y1W2.coverage Market7Z11X1Y1W2N1M1.dominates Market7Z11X1Y1W2N1M1.pairs
theorem sev1cut10 {K f S c D} (C:State K f S c 7 10 10 2 2 1 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (h:Below D Market7Z12X0Y0W3.D) (lim:Allowed K f c 1) :False:=by
  exact byEnvelope C h e Deposit7A10.checked sevenOutside10 (Deposit7A10.mono (12:Fin 16) (3:Fin 10)) (by decide) lim ((Finset.card_le_card (Finset.filter_subset _ _)).trans C.mixedSize.le) (by decide) (broadGrid (oneSound G7M1Y0.single (by decide : 1≤1))) Market7Z12X0Y0W3.coverage Market7Z12X0Y0W3N1M1.dominates Market7Z12X0Y0W3N1M1.pairs
def sevenLeft : List Caps:= [⟨6,3,3,3⟩,⟨6,3,4,2⟩,⟨6,4,3,2⟩,⟨7,3,3,2⟩,⟨8,2,2,3⟩,⟨8,2,3,2⟩,⟨8,3,2,2⟩,⟨9,2,2,2⟩,⟨10,2,2,1⟩]
def sevenBounds1 (D:Caps):Prop:=Below D Market7Z10X4Y1W3.D ∨ Below D.flip Market7Z10X4Y1W3.D ∨ Below D Market7Z7X5Y2W4.D ∨ Below D.flip Market7Z7X5Y2W4.D ∨ Below D Market7Z8X4Y3W1.D ∨ Below D.flip Market7Z8X4Y3W1.D ∨ Below D Market7Z6X5Y4W1.D ∨ Below D.flip Market7Z6X5Y4W1.D ∨ Below D Market7Z9X2Y1W5.D ∨ Below D.flip Market7Z9X2Y1W5.D ∨ Below D Market7Z7X4Y5W0.D ∨ Below D.flip Market7Z7X4Y5W0.D ∨ Below D Market7Z12X1Y2W1.D ∨ Below D.flip Market7Z12X1Y2W1.D ∨ Below D Market7Z9X3Y2W1.D ∨ Below D.flip Market7Z9X3Y2W1.D ∨ Below D Market7Z9X3Y3W0.D ∨ Below D.flip Market7Z9X3Y3W0.D ∨ Below D Market7Z11X1Y1W2.D ∨ Below D.flip Market7Z11X1Y1W2.D ∨ Below D Market7Z12X0Y0W3.D ∨ Below D.flip Market7Z12X0Y0W3.D ∨ D∈sevenLeft
instance (D):Decidable (sevenBounds1 D):=by unfold sevenBounds1;infer_instance
theorem sevenCoverage1 (D:Caps) (mem:D∈T1010K7P2Q2.leftOver):sevenBounds1 D:=of_decide_eq_true (List.all_eq_true.mp (show T1010K7P2Q2.leftOver.all (fun d=>decide (sevenBounds1 d))=true by decide +kernel) D mem)
theorem sevenState {K f S c D} (C:State K f S c 7 10 10 2 2 1 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) : D∈sevenLeft ∧ Allowed K f c 1 ∧ Allowed K f (!c) 1:=by
  have table {d U} (V:State K f S d 7 10 10 2 2 1 U) (e':edges (core K.A K.B d) (core K.A K.B (!d))=15):U∈T1010K7P2Q2.leftOver:=by
    have h:=square15Coarse K V.owns V.prefers V.tight d V.leftSize V.rightSize e' (by rw [V.pure,V.otherPure])
    rw [V.shared,V.pure,V.otherPure,V.allocation] at h
    exact h
  have rev:edges (core K.A K.B (!c)) (core K.A K.B (!(!c)))=15:=by simpa only [Bool.not_not,symmetric (core K.A K.B (!c)) (core K.A K.B c)] using e
  have al {d U} (V:State K f S d 7 10 10 2 2 1 U) (oc:0<(activeMix K f (!d)).card):Allowed K f d 1:=by
    have sub:activeMix K f (!d)⊆mixed K f (!d):=Finset.filter_subset _ _
    have sz:(mixed K f (!d)).card=1:=(congrArg Finset.card (mixed_swap K f d)).trans V.mixedSize
    have eq:=Finset.eq_of_subset_of_card_le sub (by omega)
    intro s sm
    have op:s∈activeMix K f (!d):=by rw [eq,mixed_swap]; exact sm
    exact ⟨by omega,fun _=>mixedOtherCap K V.owns V.prefers V.tight sm (Finset.mem_filter.mp op).2⟩
  have mem:=table C e
  have live:0<(activeMix K f c).card:=by by_contra! h;exact sevenInactive C e mem h
  have op:0<(activeMix K f (!c)).card:=by by_contra! h;exact sevenInactive C.flip rev (table C.flip rev) h
  have a:=al C op
  have b:=al C.flip (by simpa only [Bool.not_not] using live)
  refine ⟨?_,a,b⟩
  rcases sevenCoverage1 D mem with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact (sev1cut0 C e h a).elim
  · exact (sev1cut0 C.flip rev h b).elim
  · exact (sev1cut1 C e h a).elim
  · exact (sev1cut1 C.flip rev h b).elim
  · exact (sev1cut2 C e h a).elim
  · exact (sev1cut2 C.flip rev h b).elim
  · exact (sev1cut3 C e h a).elim
  · exact (sev1cut3 C.flip rev h b).elim
  · exact (sev1cut4 C e h a).elim
  · exact (sev1cut4 C.flip rev h b).elim
  · exact (sev1cut5 C e h a).elim
  · exact (sev1cut5 C.flip rev h b).elim
  · exact (sev1cut6 C e h a).elim
  · exact (sev1cut6 C.flip rev h b).elim
  · exact (sev1cut7 C e h a).elim
  · exact (sev1cut7 C.flip rev h b).elim
  · exact (sev1cut8 C e h a).elim
  · exact (sev1cut8 C.flip rev h b).elim
  · exact (sev1cut9 C e h a).elim
  · exact (sev1cut9 C.flip rev h b).elim
  · exact (sev1cut10 C e h a).elim
  · exact (sev1cut10 C.flip rev h b).elim
  · exact h

end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.sevenState
