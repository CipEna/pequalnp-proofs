import PEqualNP.Research.L_meta_8101.L_meta_8101_P13Envelope
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13Boxes0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13Outside
namespace Cached8101.Cross.BlockBudget
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1500000
theorem box0cut0 {K f S c D} (C:State K f S c 8 10 10 2 2 2 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (h:Below D Market8Z11X3Y2W4.D) (cnt:(activeMix K f c).card≤1) :False:=by
  exact byEnvelope C h e Deposit8A10.checked outside10 (Deposit8A10.mono (11:Fin 16) (6:Fin 7)) (by decide) (actualFive K f c) cnt (by decide) (broadGrid (oneSound G8M5Y2.single (by decide : 1≤1))) Market8Z11X3Y2W4.coverage Market8Z11X3Y2W4N1M5.dominates Market8Z11X3Y2W4N1M5.pairs
theorem box0cut1 {K f S c D} (C:State K f S c 8 10 10 2 2 2 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (h:Below D Market8Z10X3Y3W2.D) (cnt:(activeMix K f c).card≤1) :False:=by
  exact byEnvelope C h e Deposit8A10.checked outside10 (Deposit8A10.mono (10:Fin 16) (5:Fin 7)) (by decide) (actualFive K f c) cnt (by decide) (broadGrid (oneSound G8M5Y3.single (by decide : 1≤1))) Market8Z10X3Y3W2.coverage Market8Z10X3Y3W2N1M5.dominates Market8Z10X3Y3W2N1M5.pairs
theorem box0cut2 {K f S c D} (C:State K f S c 8 10 10 2 2 2 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (h:Below D Market8Z13X1Y1W3.D) (cnt:(activeMix K f c).card≤1) :False:=by
  exact byEnvelope C h e Deposit8A10.checked outside10 (Deposit8A10.mono (13:Fin 16) (4:Fin 7)) (by decide) (actualFive K f c) cnt (by decide) (broadGrid (oneSound G8M5Y1.single (by decide : 1≤1))) Market8Z13X1Y1W3.coverage Market8Z13X1Y1W3N1M5.dominates Market8Z13X1Y1W3N1M5.pairs
def p13Cover0 (D:Caps):Prop:=Below D Market8Z11X3Y2W4.D ∨ Below D Market8Z10X3Y3W2.D ∨ Below D Market8Z13X1Y1W3.D
instance (D):Decidable (p13Cover0 D):=by unfold p13Cover0;infer_instance
theorem p13Coverage0 (D:Caps) (mem:D∈T1010K8P2Q2.leftOver):p13Cover0 D:=
  of_decide_eq_true (List.all_eq_true.mp (show T1010K8P2Q2.leftOver.all (fun d=>decide (p13Cover0 d))=true by decide +kernel) D mem)
theorem noLowEight {K f S c D} (C:State K f S c 8 10 10 2 2 2 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (mem:D∈T1010K8P2Q2.leftOver) (cnt:(activeMix K f c).card≤1) :False:=by
  rcases p13Coverage0 D mem with h|h|h
  · exact box0cut0 C e h cnt
  · exact box0cut1 C e h cnt
  · exact box0cut2 C e h cnt

end Cached8101.Cross.BlockBudget
