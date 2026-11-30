import PEqualNP.Research.L_meta_8101.L_meta_8101_NL725Value
namespace Cached8101.NL725Trace
open NineLow
set_option maxRecDepth 8000
set_option linter.unusedVariables false
theorem rules14 (D : Diagram 7) : Input14 (value D) := by
  classical
  exact {
    c2539 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2540 := cutNP (fun h0 h1 => h1 h0.1)
    c2541 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2542 := cutNP (fun h0 h1 => h1 h0.1)
    c2543 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2545 := cutNP (fun h0 h1 => h1 h0.1)
    c2546 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2548 := cutNP (fun h0 h1 => h1 h0.1)
    c2549 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2550 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2551 := cutNP (fun h0 h1 => h1 h0.1)
    c2552 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2553 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2554 := NineLow.row D 6 3 (by decide)
    c2555 := cutNP (fun h0 h1 => h1 h0.1)
    c2556 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2557 := cutNP (fun h0 h1 => h1 h0.1)
    c2558 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2559 := cutNP (fun h0 h1 => h1 h0.1)
    c2560 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2562 := cutNP (fun h0 h1 => h1 h0.1)
    c2563 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2565 := cutNP (fun h0 h1 => h1 h0.1)
    c2566 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2567 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2568 := cutNP (fun h0 h1 => h1 h0.1)
    c2569 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2570 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2571 := NineLow.row D 6 4 (by decide)
    c2572 := cutNP (fun h0 h1 => h1 h0.1)
    c2575 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2576 := cutNP (fun h0 h1 => h1 h0.1)
    c2579 := cutNP (fun h0 h1 => h1 h0.1)
    c2580 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2582 := cutNP (fun h0 h1 => h1 h0.1)
    c2583 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2584 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2585 := cutNP (fun h0 h1 => h1 h0.1)
    c2586 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2587 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2588 := NineLow.row D 6 5 (by decide)
    c2589 := cutNP (fun h0 h1 => h1 h0.1)
    c2590 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2591 := cutNP (fun h0 h1 => h1 h0.1)
    c2592 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2593 := cutNP (fun h0 h1 => h1 h0.1)
    c2594 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2596 := cutNP (fun h0 h1 => h1 h0.1)
    c2597 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2599 := cutNP (fun h0 h1 => h1 h0.1)
    c2600 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2601 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2602 := cutNP (fun h0 h1 => h1 h0.1)
    c2603 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2604 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2605 := NineLow.row D 6 7 (by decide)
    c2606 := cutNP (fun h0 h1 => h1 (D.lex 0 (by decide) (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c2608 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 0 (by decide) (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2609 := cutNP (fun h0 h1 => h1 (D.lex 1 (by decide) (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c2611 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 1 (by decide) (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2612 := cutNP (fun h0 h1 => h1 (D.lex 2 (by decide) (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c2614 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 2 (by decide) (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2615 := cutNP (fun h0 h1 => h1 (D.lex 3 (by decide) (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c2617 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 3 (by decide) (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2618 := cutNP (fun h0 h1 => h1 (D.lex 4 (by decide) (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c2620 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 4 (by decide) (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2621 := cutNP (fun h0 h1 => h1 (D.lex 5 (by decide) (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c2624 := cutNN (fun h0 h1 => PeerSix.capacityCut {0,1} (D.owner 2 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2625 := cutNN (fun h0 h1 => PeerSix.capacityCut {0,2} (D.owner 2 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2626 := cutNN (fun h0 h1 => PeerSix.capacityCut {0,3} (D.owner 2 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2627 := cutNN (fun h0 h1 => PeerSix.capacityCut {0,4} (D.owner 2 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2628 := cutNN (fun h0 h1 => PeerSix.capacityCut {0,5} (D.owner 2 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2629 := cutNN (fun h0 h1 => PeerSix.capacityCut {0,6} (D.owner 2 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2630 := cutNN (fun h0 h1 => PeerSix.capacityCut {0,7} (D.owner 2 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2631 := cutNN (fun h0 h1 => PeerSix.capacityCut {1,2} (D.owner 2 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2632 := cutNN (fun h0 h1 => PeerSix.capacityCut {1,3} (D.owner 2 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2633 := cutNN (fun h0 h1 => PeerSix.capacityCut {1,4} (D.owner 2 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2634 := cutNN (fun h0 h1 => PeerSix.capacityCut {1,5} (D.owner 2 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2635 := cutNN (fun h0 h1 => PeerSix.capacityCut {1,6} (D.owner 2 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2636 := cutNN (fun h0 h1 => PeerSix.capacityCut {1,7} (D.owner 2 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
  }
theorem rules15 (D : Diagram 7) : Input15 (value D) := by
  classical
  exact {
    c2637 := cutNN (fun h0 h1 => PeerSix.capacityCut {2,3} (D.owner 2 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2638 := cutNN (fun h0 h1 => PeerSix.capacityCut {2,4} (D.owner 2 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2639 := cutNN (fun h0 h1 => PeerSix.capacityCut {2,5} (D.owner 2 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2640 := cutNN (fun h0 h1 => PeerSix.capacityCut {2,6} (D.owner 2 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2641 := cutNN (fun h0 h1 => PeerSix.capacityCut {2,7} (D.owner 2 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2642 := cutNN (fun h0 h1 => PeerSix.capacityCut {3,4} (D.owner 2 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2643 := cutNN (fun h0 h1 => PeerSix.capacityCut {3,5} (D.owner 2 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2644 := cutNN (fun h0 h1 => PeerSix.capacityCut {3,6} (D.owner 2 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2645 := cutNN (fun h0 h1 => PeerSix.capacityCut {3,7} (D.owner 2 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2646 := cutNN (fun h0 h1 => PeerSix.capacityCut {4,5} (D.owner 2 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2647 := cutNN (fun h0 h1 => PeerSix.capacityCut {4,6} (D.owner 2 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2648 := cutNN (fun h0 h1 => PeerSix.capacityCut {4,7} (D.owner 2 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2649 := cutNN (fun h0 h1 => PeerSix.capacityCut {5,6} (D.owner 2 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2650 := cutNN (fun h0 h1 => PeerSix.capacityCut {5,7} (D.owner 2 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2651 := cutNN (fun h0 h1 => PeerSix.capacityCut {6,7} (D.owner 2 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2652 := cutNN (fun h0 h1 => PeerSix.capacityCut {0,1} (D.owner 3 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2653 := cutNN (fun h0 h1 => PeerSix.capacityCut {0,2} (D.owner 3 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2654 := cutNN (fun h0 h1 => PeerSix.capacityCut {0,3} (D.owner 3 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2655 := cutNN (fun h0 h1 => PeerSix.capacityCut {0,4} (D.owner 3 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2656 := cutNN (fun h0 h1 => PeerSix.capacityCut {0,5} (D.owner 3 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2657 := cutNN (fun h0 h1 => PeerSix.capacityCut {0,6} (D.owner 3 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2658 := cutNN (fun h0 h1 => PeerSix.capacityCut {0,7} (D.owner 3 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2659 := cutNN (fun h0 h1 => PeerSix.capacityCut {1,2} (D.owner 3 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2660 := cutNN (fun h0 h1 => PeerSix.capacityCut {1,3} (D.owner 3 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2661 := cutNN (fun h0 h1 => PeerSix.capacityCut {1,4} (D.owner 3 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2662 := cutNN (fun h0 h1 => PeerSix.capacityCut {1,5} (D.owner 3 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2663 := cutNN (fun h0 h1 => PeerSix.capacityCut {1,6} (D.owner 3 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2664 := cutNN (fun h0 h1 => PeerSix.capacityCut {1,7} (D.owner 3 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2665 := cutNN (fun h0 h1 => PeerSix.capacityCut {2,3} (D.owner 3 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2666 := cutNN (fun h0 h1 => PeerSix.capacityCut {2,4} (D.owner 3 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2667 := cutNN (fun h0 h1 => PeerSix.capacityCut {2,5} (D.owner 3 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2668 := cutNN (fun h0 h1 => PeerSix.capacityCut {2,6} (D.owner 3 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2669 := cutNN (fun h0 h1 => PeerSix.capacityCut {2,7} (D.owner 3 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2670 := cutNN (fun h0 h1 => PeerSix.capacityCut {3,4} (D.owner 3 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2671 := cutNN (fun h0 h1 => PeerSix.capacityCut {3,5} (D.owner 3 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2672 := cutNN (fun h0 h1 => PeerSix.capacityCut {3,6} (D.owner 3 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2673 := cutNN (fun h0 h1 => PeerSix.capacityCut {3,7} (D.owner 3 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2674 := cutNN (fun h0 h1 => PeerSix.capacityCut {4,5} (D.owner 3 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2675 := cutNN (fun h0 h1 => PeerSix.capacityCut {4,6} (D.owner 3 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2676 := cutNN (fun h0 h1 => PeerSix.capacityCut {4,7} (D.owner 3 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2677 := cutNN (fun h0 h1 => PeerSix.capacityCut {5,6} (D.owner 3 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2678 := cutNN (fun h0 h1 => PeerSix.capacityCut {5,7} (D.owner 3 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2679 := cutNN (fun h0 h1 => PeerSix.capacityCut {6,7} (D.owner 3 (by decide) (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2685 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,4,5} (D.width 7) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c2695 := cutNN (fun h0 h1 => PeerSix.capacityCut {0,1} (D.ownSmall 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2696 := cutNN (fun h0 h1 => PeerSix.capacityCut {0,2} (D.ownSmall 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2697 := cutNN (fun h0 h1 => PeerSix.capacityCut {0,3} (D.ownSmall 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2698 := cutNN (fun h0 h1 => PeerSix.capacityCut {0,4} (D.ownSmall 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2699 := cutNN (fun h0 h1 => PeerSix.capacityCut {0,5} (D.ownSmall 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2700 := cutNN (fun h0 h1 => PeerSix.capacityCut {0,6} (D.ownSmall 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2702 := cutNN (fun h0 h1 => PeerSix.capacityCut {1,2} (D.ownSmall 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2703 := cutNN (fun h0 h1 => PeerSix.capacityCut {1,3} (D.ownSmall 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2704 := cutNN (fun h0 h1 => PeerSix.capacityCut {1,4} (D.ownSmall 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2705 := cutNN (fun h0 h1 => PeerSix.capacityCut {1,5} (D.ownSmall 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2706 := cutNN (fun h0 h1 => PeerSix.capacityCut {1,6} (D.ownSmall 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2708 := cutNN (fun h0 h1 => PeerSix.capacityCut {2,3} (D.ownSmall 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2709 := cutNN (fun h0 h1 => PeerSix.capacityCut {2,4} (D.ownSmall 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2710 := cutNN (fun h0 h1 => PeerSix.capacityCut {2,5} (D.ownSmall 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2711 := cutNN (fun h0 h1 => PeerSix.capacityCut {2,6} (D.ownSmall 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2714 := cutNN (fun h0 h1 => PeerSix.capacityCut {3,5} (D.ownSmall 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2715 := cutNN (fun h0 h1 => PeerSix.capacityCut {3,6} (D.ownSmall 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2717 := cutNN (fun h0 h1 => PeerSix.capacityCut {4,5} (D.ownSmall 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2718 := cutNN (fun h0 h1 => PeerSix.capacityCut {4,6} (D.ownSmall 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2720 := cutNN (fun h0 h1 => PeerSix.capacityCut {5,6} (D.ownSmall 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2724 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2725 := cutNP (fun h0 h1 => h1 h0.1)
    c2726 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2727 := cutNP (fun h0 h1 => h1 h0.1)
    c2728 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2730 := cutNP (fun h0 h1 => h1 h0.1)
    c2732 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2733 := cutNP (fun h0 h1 => h1 h0.1)
    c2734 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2735 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2736 := cutNP (fun h0 h1 => h1 h0.1)
    c2737 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2738 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2739 := NineLow.row D 7 0 (by decide)
    c2741 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2742 := cutNP (fun h0 h1 => h1 h0.1)
  }

end Cached8101.NL725Trace
