import PEqualNP.Research.L_meta_8101.L_meta_8101_TD700Value
namespace Cached8101.TD700Trace
open SevenTenProjection
set_option maxRecDepth 8000
set_option linter.unusedVariables false
theorem rules20 (D : Diagram 3) : Input20 (value D) := by
  classical
  exact {
    c2650 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2651 := cutNP (fun h0 h1 => h1 h0.1)
    c2653 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2654 := cutNP (fun h0 h1 => h1 h0.1)
    c2656 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2657 := cutNP (fun h0 h1 => h1 h0.1)
    c2659 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2660 := row3 D 6 7 (by decide) (by decide)
    c2661 := cutNP (fun h0 h1 => h1 (D.lex 0 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c2662 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 0 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2663 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 0 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2664 := cutPPPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 0 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2666 := cutNNPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 0 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2668 := cutNP (fun h0 h1 => h1 (D.lex 1 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c2669 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 1 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2670 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 1 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2671 := cutPPPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 1 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2672 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 1 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2673 := cutNNPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 1 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2675 := cutNP (fun h0 h1 => h1 (D.lex 2 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c2676 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 2 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2677 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 2 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2678 := cutPPPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 2 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2679 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 2 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2680 := cutNNPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 2 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2682 := cutNP (fun h0 h1 => h1 (D.lex 3 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c2683 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 3 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2684 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 3 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2685 := cutPPPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 3 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2686 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 3 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2687 := cutNNPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 3 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2689 := cutNP (fun h0 h1 => h1 (D.lex 4 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c2690 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 4 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2691 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 4 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2692 := cutPPPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 4 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2693 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 4 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2694 := cutNNPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 4 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2696 := cutNP (fun h0 h1 => h1 (D.lex 5 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c2697 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 5 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2698 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 5 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2699 := cutPPPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 5 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2700 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 5 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2703 := cutNP (fun h0 h1 => h0)
    c2704 := cutNP (fun h0 h1 => h0)
    c2705 := cutNP (fun h0 h1 => h0)
    c2706 := cutNP (fun h0 h1 => h0)
    c2707 := cutNP (fun h0 h1 => h0)
    c2708 := cutNP (fun h0 h1 => h0)
    c2709 := cutNP (fun h0 h1 => h0)
    c2710 := cutNP (fun h0 h1 => h1 h0.1)
    c2711 := cutNNP (fun h0 h1 h2 => h2 (h0.2 1 (by decide) h1))
    c2712 := cutNNP (fun h0 h1 h2 => h2 (h0.2 2 (by decide) h1))
    c2713 := cutNNP (fun h0 h1 h2 => h2 (h0.2 3 (by decide) h1))
    c2714 := cutNNP (fun h0 h1 h2 => h2 (h0.2 4 (by decide) h1))
    c2715 := cutNNP (fun h0 h1 h2 => h2 (h0.2 5 (by decide) h1))
    c2718 := cutNP (fun h0 h1 => h1 h0.1)
    c2719 := cutNNP (fun h0 h1 h2 => h2 (h0.2 1 (by decide) h1))
    c2720 := cutNNP (fun h0 h1 h2 => h2 (h0.2 2 (by decide) h1))
    c2721 := cutNNP (fun h0 h1 h2 => h2 (h0.2 3 (by decide) h1))
    c2722 := cutNNP (fun h0 h1 h2 => h2 (h0.2 4 (by decide) h1))
    c2723 := cutNNP (fun h0 h1 h2 => h2 (h0.2 5 (by decide) h1))
    c2724 := cutNNP (fun h0 h1 h2 => h2 (h0.2 6 (by decide) h1))
    c2726 := cutNP (fun h0 h1 => h1 h0.1)
    c2727 := cutNNP (fun h0 h1 h2 => h2 (h0.2 1 (by decide) h1))
    c2728 := cutNNP (fun h0 h1 h2 => h2 (h0.2 2 (by decide) h1))
    c2729 := cutNNP (fun h0 h1 h2 => h2 (h0.2 3 (by decide) h1))
    c2730 := cutNNP (fun h0 h1 h2 => h2 (h0.2 4 (by decide) h1))
    c2731 := cutNNP (fun h0 h1 h2 => h2 (h0.2 5 (by decide) h1))
    c2732 := cutNNP (fun h0 h1 h2 => h2 (h0.2 6 (by decide) h1))
    c2734 := cutNP (fun h0 h1 => h1 h0.1)
    c2736 := cutNNP (fun h0 h1 h2 => h2 (h0.2 2 (by decide) h1))
    c2737 := cutNNP (fun h0 h1 h2 => h2 (h0.2 3 (by decide) h1))
    c2738 := cutNNP (fun h0 h1 h2 => h2 (h0.2 4 (by decide) h1))
    c2739 := cutNNP (fun h0 h1 h2 => h2 (h0.2 5 (by decide) h1))
    c2740 := cutNNP (fun h0 h1 h2 => h2 (h0.2 6 (by decide) h1))
    c2742 := cutNP (fun h0 h1 => h1 h0.1)
    c2744 := cutNNP (fun h0 h1 h2 => h2 (h0.2 2 (by decide) h1))
    c2745 := cutNNP (fun h0 h1 h2 => h2 (h0.2 3 (by decide) h1))
    c2746 := cutNNP (fun h0 h1 h2 => h2 (h0.2 4 (by decide) h1))
    c2747 := cutNNP (fun h0 h1 h2 => h2 (h0.2 5 (by decide) h1))
  }
theorem rules21 (D : Diagram 3) : Input21 (value D) := by
  classical
  exact {
    c2748 := cutNNP (fun h0 h1 h2 => h2 (h0.2 6 (by decide) h1))
    c2750 := chooseRow D 0 (by decide)
    c2751 := cutNP (fun h0 h1 => h0)
    c2752 := cutNP (fun h0 h1 => h0)
    c2753 := cutNP (fun h0 h1 => h0)
    c2754 := cutNP (fun h0 h1 => h0)
    c2755 := cutNP (fun h0 h1 => h0)
    c2756 := cutNP (fun h0 h1 => h0)
    c2758 := cutNP (fun h0 h1 => h1 h0.1)
    c2759 := cutNNP (fun h0 h1 h2 => h2 (h0.2 0 (by decide) h1))
    c2760 := cutNNP (fun h0 h1 h2 => h2 (h0.2 2 (by decide) h1))
    c2761 := cutNNP (fun h0 h1 h2 => h2 (h0.2 3 (by decide) h1))
    c2762 := cutNNP (fun h0 h1 h2 => h2 (h0.2 4 (by decide) h1))
    c2763 := cutNNP (fun h0 h1 h2 => h2 (h0.2 5 (by decide) h1))
    c2766 := cutNP (fun h0 h1 => h1 h0.1)
    c2767 := cutNNP (fun h0 h1 h2 => h2 (h0.2 0 (by decide) h1))
    c2768 := cutNNP (fun h0 h1 h2 => h2 (h0.2 2 (by decide) h1))
    c2769 := cutNNP (fun h0 h1 h2 => h2 (h0.2 3 (by decide) h1))
    c2770 := cutNNP (fun h0 h1 h2 => h2 (h0.2 4 (by decide) h1))
    c2771 := cutNNP (fun h0 h1 h2 => h2 (h0.2 5 (by decide) h1))
    c2772 := cutNNP (fun h0 h1 h2 => h2 (h0.2 6 (by decide) h1))
    c2774 := cutNP (fun h0 h1 => h1 h0.1)
    c2775 := cutNNP (fun h0 h1 h2 => h2 (h0.2 0 (by decide) h1))
    c2776 := cutNNP (fun h0 h1 h2 => h2 (h0.2 2 (by decide) h1))
    c2777 := cutNNP (fun h0 h1 h2 => h2 (h0.2 3 (by decide) h1))
    c2778 := cutNNP (fun h0 h1 h2 => h2 (h0.2 4 (by decide) h1))
    c2779 := cutNNP (fun h0 h1 h2 => h2 (h0.2 5 (by decide) h1))
    c2780 := cutNNP (fun h0 h1 h2 => h2 (h0.2 6 (by decide) h1))
    c2782 := cutNP (fun h0 h1 => h1 h0.1)
    c2785 := cutNNP (fun h0 h1 h2 => h2 (h0.2 3 (by decide) h1))
    c2786 := cutNNP (fun h0 h1 h2 => h2 (h0.2 4 (by decide) h1))
    c2787 := cutNNP (fun h0 h1 h2 => h2 (h0.2 5 (by decide) h1))
    c2788 := cutNNP (fun h0 h1 h2 => h2 (h0.2 6 (by decide) h1))
    c2790 := cutNP (fun h0 h1 => h1 h0.1)
    c2791 := cutNNP (fun h0 h1 h2 => h2 (h0.2 0 (by decide) h1))
    c2792 := cutNNP (fun h0 h1 h2 => h2 (h0.2 2 (by decide) h1))
    c2793 := cutNNP (fun h0 h1 h2 => h2 (h0.2 3 (by decide) h1))
    c2794 := cutNNP (fun h0 h1 h2 => h2 (h0.2 4 (by decide) h1))
    c2795 := cutNNP (fun h0 h1 h2 => h2 (h0.2 5 (by decide) h1))
    c2796 := cutNNP (fun h0 h1 h2 => h2 (h0.2 6 (by decide) h1))
    c2798 := chooseRow D 1 (by decide)
    c2799 := cutNP (fun h0 h1 => h0)
    c2800 := cutNP (fun h0 h1 => h0)
    c2801 := cutNP (fun h0 h1 => h0)
    c2802 := cutNP (fun h0 h1 => h0)
    c2803 := cutNP (fun h0 h1 => h0)
    c2804 := cutNP (fun h0 h1 => h0)
    c2805 := cutNP (fun h0 h1 => h0)
    c2806 := cutNP (fun h0 h1 => h1 h0.1)
    c2807 := cutNNP (fun h0 h1 h2 => h2 (h0.2 0 (by decide) h1))
    c2808 := cutNNP (fun h0 h1 h2 => h2 (h0.2 1 (by decide) h1))
    c2809 := cutNNP (fun h0 h1 h2 => h2 (h0.2 3 (by decide) h1))
    c2810 := cutNNP (fun h0 h1 h2 => h2 (h0.2 4 (by decide) h1))
    c2814 := cutNP (fun h0 h1 => h1 h0.1)
    c2815 := cutNNP (fun h0 h1 h2 => h2 (h0.2 0 (by decide) h1))
    c2816 := cutNNP (fun h0 h1 h2 => h2 (h0.2 1 (by decide) h1))
    c2817 := cutNNP (fun h0 h1 h2 => h2 (h0.2 3 (by decide) h1))
    c2818 := cutNNP (fun h0 h1 h2 => h2 (h0.2 4 (by decide) h1))
    c2819 := cutNNP (fun h0 h1 h2 => h2 (h0.2 5 (by decide) h1))
    c2822 := cutNP (fun h0 h1 => h1 h0.1)
    c2823 := cutNNP (fun h0 h1 h2 => h2 (h0.2 0 (by decide) h1))
    c2824 := cutNNP (fun h0 h1 h2 => h2 (h0.2 1 (by decide) h1))
    c2825 := cutNNP (fun h0 h1 h2 => h2 (h0.2 3 (by decide) h1))
    c2826 := cutNNP (fun h0 h1 h2 => h2 (h0.2 4 (by decide) h1))
    c2827 := cutNNP (fun h0 h1 h2 => h2 (h0.2 5 (by decide) h1))
    c2828 := cutNNP (fun h0 h1 h2 => h2 (h0.2 6 (by decide) h1))
    c2830 := cutNP (fun h0 h1 => h1 h0.1)
    c2832 := cutNNP (fun h0 h1 h2 => h2 (h0.2 1 (by decide) h1))
    c2833 := cutNNP (fun h0 h1 h2 => h2 (h0.2 3 (by decide) h1))
    c2834 := cutNNP (fun h0 h1 h2 => h2 (h0.2 4 (by decide) h1))
    c2835 := cutNNP (fun h0 h1 h2 => h2 (h0.2 5 (by decide) h1))
    c2836 := cutNNP (fun h0 h1 h2 => h2 (h0.2 6 (by decide) h1))
    c2838 := cutNP (fun h0 h1 => h1 h0.1)
    c2840 := cutNNP (fun h0 h1 h2 => h2 (h0.2 1 (by decide) h1))
    c2841 := cutNNP (fun h0 h1 h2 => h2 (h0.2 3 (by decide) h1))
    c2842 := cutNNP (fun h0 h1 h2 => h2 (h0.2 4 (by decide) h1))
    c2843 := cutNNP (fun h0 h1 h2 => h2 (h0.2 5 (by decide) h1))
    c2844 := cutNNP (fun h0 h1 h2 => h2 (h0.2 6 (by decide) h1))
    c2846 := chooseRow D 2 (by decide)
    c2847 := cutNP (fun h0 h1 => h0)
  }

end Cached8101.TD700Trace
