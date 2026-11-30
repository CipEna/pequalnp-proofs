import PEqualNP.Research.L_meta_8101.L_meta_8101_RX610Value
namespace Cached8101.RX610Trace
open RecipSix
set_option maxRecDepth 8000
set_option linter.unusedVariables false
theorem rules14 (D : Diagram true false) : Input14 (value D) := by
  classical
  exact {
    c2542 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2543 := cutNP (fun h0 h1 => h1 h0.1)
    c2545 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2546 := RecipSix.row D 5 7 (by decide)
    c2547 := cutNP (fun h0 h1 => h1 (D.lex 0 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c2548 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 0 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2549 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 0 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2552 := cutNNPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 0 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2558 := cutNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 0 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c2578 := cutNP (fun h0 h1 => h1 (D.lex 1 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c2579 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 1 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2580 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 1 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2582 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 1 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2583 := cutNNPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 1 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2589 := cutNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 1 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c2609 := cutNP (fun h0 h1 => h1 (D.lex 2 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c2610 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 2 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2611 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 2 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2612 := cutPPPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 2 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2613 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 2 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2614 := cutNNPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 2 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2618 := cutPPNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 2 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c2640 := cutNP (fun h0 h1 => h1 (D.lex 3 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c2641 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 3 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2642 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 3 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2643 := cutPPPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 3 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2644 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 3 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2645 := cutNNPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 3 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2649 := cutPPNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 3 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c2671 := cutNP (fun h0 h1 => h1 (D.lex 4 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c2672 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 4 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2674 := cutPPPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 4 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2675 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 4 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2679 := cutPPPPNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 4 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun _ => h5,fun _ => h4⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c2680 := cutPPNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 4 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c2758 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,2,3,4} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2759 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,2,3,5} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2761 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,2,3,7} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2762 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,2,3,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2763 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,2,4,5} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2765 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,2,4,7} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2766 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,2,4,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2768 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,2,5,7} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2769 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,2,5,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2772 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,2,7,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2773 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,3,4,5} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2776 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,3,4,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2778 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,3,5,7} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2779 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,3,5,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2782 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,3,7,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2784 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,4,5,7} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2785 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,4,5,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2791 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,5,7,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2793 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,3,4,5} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2796 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,3,4,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2799 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,3,5,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2805 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,4,5,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2811 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,5,7,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2814 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {3,4,5,7} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2815 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {3,4,5,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2818 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {3,4,7,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2849 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,2,3,4} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2850 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,2,3,5} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2852 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,2,3,7} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2853 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,2,3,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2854 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,2,4,5} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2856 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,2,4,7} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2857 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,2,4,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2859 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,2,5,7} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2860 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,2,5,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2863 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,2,7,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2864 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,3,4,5} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2866 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,3,4,7} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2867 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,3,4,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2869 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,3,5,7} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2870 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,3,5,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2873 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,3,7,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2875 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,4,5,7} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2876 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,4,5,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2879 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,4,7,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
  }
theorem rules15 (D : Diagram true false) : Input15 (value D) := by
  classical
  exact {
    c2882 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,5,7,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2919 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,3,4,5} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2921 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,3,4,7} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2922 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,3,4,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2924 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,3,5,7} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2925 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,3,5,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2927 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,3,6,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2928 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,3,7,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2930 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,4,5,7} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2931 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,4,5,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2934 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,4,7,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2936 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,5,6,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2937 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,5,7,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2939 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {3,4,5,6} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2940 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {3,4,5,7} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2941 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {3,4,5,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2946 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {3,5,6,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2949 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {4,5,6,7} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2960 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,3,4} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2961 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,3,5} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2963 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,3,7} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2964 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,3,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2965 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,4,5} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2967 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,4,7} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2968 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,4,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2970 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,5,7} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2971 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,5,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2974 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,7,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2990 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,3,4,5} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2991 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,3,4,6} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2992 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,3,4,7} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2993 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,3,4,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2995 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,3,5,7} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2996 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,3,5,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2998 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,3,6,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2999 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,3,7,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3001 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,4,5,7} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3002 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,4,5,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3008 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,5,7,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3025 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,3,4,5} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3027 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,3,4,7} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3028 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,3,4,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3030 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,3,5,7} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3031 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,3,5,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3033 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,3,6,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3034 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,3,7,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3036 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,4,5,7} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3037 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,4,5,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3040 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,4,7,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3043 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,5,7,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3065 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {3,4,5,6} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3066 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {3,4,5,7} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3067 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {3,4,5,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3069 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {3,4,6,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3070 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {3,4,7,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3072 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {3,5,6,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3073 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {3,5,7,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3074 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {3,6,7,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3076 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {4,5,6,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3077 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {4,5,7,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3081 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,2,4} (D.dual rfl 3 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3082 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,2,5} (D.dual rfl 3 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3084 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,2,7} (D.dual rfl 3 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3085 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,2,8} (D.dual rfl 3 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3094 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,4,8} (D.dual rfl 3 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3099 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,6,8} (D.dual rfl 3 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3106 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,2,4,5} (D.dual rfl 3 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3108 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,2,4,7} (D.dual rfl 3 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3109 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,2,4,8} (D.dual rfl 3 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3111 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,2,5,7} (D.dual rfl 3 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3112 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,2,5,8} (D.dual rfl 3 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3114 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,2,6,8} (D.dual rfl 3 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3126 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,4,5,6} (D.dual rfl 3 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3127 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,4,5,7} (D.dual rfl 3 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3128 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,4,5,8} (D.dual rfl 3 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3130 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,4,6,8} (D.dual rfl 3 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3133 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,5,6,8} (D.dual rfl 3 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3141 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,2,4,5} (D.dual rfl 3 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3143 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,2,4,7} (D.dual rfl 3 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3144 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,2,4,8} (D.dual rfl 3 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
  }

end Cached8101.RX610Trace
