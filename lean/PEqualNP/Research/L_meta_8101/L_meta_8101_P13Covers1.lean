import PEqualNP.Research.L_meta_8101.L_meta_8101_P13Envelope
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13Boxes1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13Boxes2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13Outside
namespace Cached8101.Cross.BlockBudget
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1500000
theorem box1cut0 {K f S c D} (C:State K f S c 8 10 10 2 2 2 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (h:Below D Market8Z10X3Y1W4.D) (lim:Allowed K f c 1) :False:=by
  exact byEnvelope C h e Deposit8A10.checked outside10 (Deposit8A10.mono (10:Fin 16) (5:Fin 7)) (by decide) lim ((Finset.card_le_card (Finset.filter_subset _ _)).trans C.mixedSize.le) (by decide) (broadGrid (twoSound G8M1Y1.single G8M1Y1.double)) Market8Z10X3Y1W4.coverage Market8Z10X3Y1W4N2M1.dominates Market8Z10X3Y1W4N2M1.pairs
theorem box1cut1 {K f S c D} (C:State K f S c 8 10 10 2 2 2 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (h:Below D Market8Z13X1Y0W3.D) (lim:Allowed K f c 1) :False:=by
  exact byEnvelope C h e Deposit8A10.checked outside10 (Deposit8A10.mono (13:Fin 16) (3:Fin 7)) (by decide) lim ((Finset.card_le_card (Finset.filter_subset _ _)).trans C.mixedSize.le) (by decide) (broadGrid (twoSound G8M1Y0.single G8M1Y0.double)) Market8Z13X1Y0W3.coverage Market8Z13X1Y0W3N2M1.dominates Market8Z13X1Y0W3N2M1.pairs
theorem box1cut2 {K f S c D} (C:State K f S c 8 10 10 2 2 2 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (h:Below D Market8Z10X3Y2W1.D) (lim:Allowed K f c 1) :False:=by
  exact byEnvelope C h e Deposit8A9.checked outside9 (Deposit8A9.mono (10:Fin 16) (3:Fin 7)) (by decide) lim ((Finset.card_le_card (Finset.filter_subset _ _)).trans C.mixedSize.le) (by decide) (broadGrid (twoSound G8M1Y2.single G8M1Y2.double)) Market8Z10X3Y2W1.coverage Market8Z10X3Y2W1N2M1.dominates Market8Z10X3Y2W1N2M1.pairs
theorem box1cut3 {K f S c D} (C:State K f S c 8 10 10 2 2 2 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (h:Below D Market8Z12X2Y1W1.D) (lim:Allowed K f c 1) :False:=by
  exact byEnvelope C h e Deposit8A9.checked outside9 (Deposit8A9.mono (12:Fin 16) (2:Fin 7)) (by decide) lim ((Finset.card_le_card (Finset.filter_subset _ _)).trans C.mixedSize.le) (by decide) (broadGrid (twoSound G8M1Y1.single G8M1Y1.double)) Market8Z12X2Y1W1.coverage Market8Z12X2Y1W1N2M1.dominates Market8Z12X2Y1W1N2M1.pairs
theorem box1cut4 {K f S c D} (C:State K f S c 8 10 10 2 2 2 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (h:Below D Market8Z11X3Y3W0.D) (lim:Allowed K f c 1) :False:=by
  exact byEnvelope C h e Deposit8A8.checked outside8 (Deposit8A8.mono (11:Fin 16) (3:Fin 7)) (by decide) lim ((Finset.card_le_card (Finset.filter_subset _ _)).trans C.mixedSize.le) (by decide) (broadGrid (twoSound G8M1Y3.single G8M1Y3.double)) Market8Z11X3Y3W0.coverage Market8Z11X3Y3W0N2M1.dominates Market8Z11X3Y3W0N2M1.pairs
theorem box1cut5 {K f S c D} (C:State K f S c 8 10 10 2 2 2 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (h:Below D Market8Z9X2Y2W2.D) (lim:Allowed K f c 1) :False:=by
  exact byEnvelope C h e Deposit8A10.checked outside10 (Deposit8A10.mono (9:Fin 16) (4:Fin 7)) (by decide) lim ((Finset.card_le_card (Finset.filter_subset _ _)).trans C.mixedSize.le) (by decide) (broadGrid (twoSound G8M1Y2.single G8M1Y2.double)) Market8Z9X2Y2W2.coverage Market8Z9X2Y2W2N2M1.dominates Market8Z9X2Y2W2N2M1.pairs
def p13Cover1 (D:Caps):Prop:=Below D Market8Z10X3Y1W4.D ∨ Below D.flip Market8Z10X3Y1W4.D ∨ Below D Market8Z13X1Y0W3.D ∨ Below D.flip Market8Z13X1Y0W3.D ∨ Below D Market8Z10X3Y2W1.D ∨ Below D.flip Market8Z10X3Y2W1.D ∨ Below D Market8Z12X2Y1W1.D ∨ Below D.flip Market8Z12X2Y1W1.D ∨ Below D Market8Z11X3Y3W0.D ∨ Below D.flip Market8Z11X3Y3W0.D ∨ Below D Market8Z9X2Y2W2.D ∨ Below D.flip Market8Z9X2Y2W2.D ∨ D=secondSquare
instance (D):Decidable (p13Cover1 D):=by unfold p13Cover1;infer_instance
theorem p13Coverage1 (D:Caps) (mem:D∈T1010K8P2Q2.leftOver):p13Cover1 D:=
  of_decide_eq_true (List.all_eq_true.mp (show T1010K8P2Q2.leftOver.all (fun d=>decide (p13Cover1 d))=true by decide +kernel) D mem)

end Cached8101.Cross.BlockBudget
