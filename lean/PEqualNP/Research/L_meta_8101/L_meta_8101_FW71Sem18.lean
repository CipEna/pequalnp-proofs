import PEqualNP.Research.L_meta_8101.L_meta_8101_FW71Value
namespace Cached8101.FW71Trace
open FullSix
variable {single : Bool}
set_option maxRecDepth 12000
set_option linter.unusedVariables false
theorem rules36 (D : Diagram 0 true) : Input36 (value D) := by
  classical
  exact {
    c4741 := cutPPNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 1 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c4745 := cutNNPPPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 1 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c4749 := cutNNNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 1 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c4753 := cutNP (fun h0 h1 => h1 (D.lex 2 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c4754 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 2 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c4755 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 2 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c4756 := cutPPPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 2 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c4757 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 2 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c4758 := cutNNPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 2 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c4761 := cutPPPPNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 2 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun _ => h5,fun _ => h4⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c4762 := cutPPNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 2 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c4763 := cutPPNNNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 2 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun _ => h5,fun _ => h4⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c4764 := cutNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 2 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c4769 := cutPPPPPPNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 2 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun _ => h7,fun _ => h6⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c4770 := cutPPPPNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 2 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun _ => h5,fun _ => h4⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c4771 := cutPPPPNNNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 2 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun _ => h5,fun _ => h4⟩
      · exact ⟨fun _ => h7,fun _ => h6⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c4772 := cutPPNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 2 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c4776 := cutNNPPPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 2 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c4784 := cutNP (fun h0 h1 => h1 (D.lex 3 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c4785 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 3 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c4786 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 3 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c4787 := cutPPPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 3 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c4788 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 3 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c4789 := cutNNPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 3 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c4791 := cutPPPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 3 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c4792 := cutPPPPNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 3 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun _ => h5,fun _ => h4⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c4793 := cutPPNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 3 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c4800 := cutPPPPPPNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 3 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun _ => h7,fun _ => h6⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c4801 := cutPPPPNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 3 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun _ => h5,fun _ => h4⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c4803 := cutPPNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 3 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c4805 := cutPPNNNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 3 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun _ => h5,fun _ => h4⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c4815 := cutNP (fun h0 h1 => h1 (D.lex 4 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c4816 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 4 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c4817 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 4 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c4818 := cutPPPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 4 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c4819 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 4 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c4820 := cutNNPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 4 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c4823 := cutPPPPNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 4 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun _ => h5,fun _ => h4⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c4824 := cutPPNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 4 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c4827 := cutNNPPNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 4 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun _ => h5,fun _ => h4⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c4831 := cutPPPPPPNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 4 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun _ => h7,fun _ => h6⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c4832 := cutPPPPNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 4 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun _ => h5,fun _ => h4⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c4833 := cutPPPPNNNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 4 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun _ => h5,fun _ => h4⟩
      · exact ⟨fun _ => h7,fun _ => h6⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c4834 := cutPPNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 4 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c4835 := cutPPNNPPNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 4 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun _ => h7,fun _ => h6⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c4846 := cutNP (fun h0 h1 => h1 ((D.sortedOwners rfl 0 1 (by decide)).1 h0))
    c4847 := cutNNNP (fun h0 h1 h2 h3 => h3 ((D.sortedOwners rfl 0 1 (by decide)).2 ⟨fun _ => h1,fun _ => h0⟩ h2))
    c4849 := cutNP (fun h0 h1 => h1 ((D.sortedOwners rfl 1 2 (by decide)).1 h0))
    c4851 := cutPPNP (fun h0 h1 h2 h3 => h3 ((D.sortedOwners rfl 1 2 (by decide)).2 ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩ h2))
    c4852 := cutNP (fun h0 h1 => h1 ((D.sortedOwners rfl 2 3 (by decide)).1 h0))
    c4854 := cutPPNP (fun h0 h1 h2 h3 => h3 ((D.sortedOwners rfl 2 3 (by decide)).2 ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩ h2))
  }

end Cached8101.FW71Trace
