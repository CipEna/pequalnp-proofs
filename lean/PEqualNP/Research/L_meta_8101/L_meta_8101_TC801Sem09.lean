import PEqualNP.Research.L_meta_8101.L_meta_8101_TC801Value
namespace Cached8101.TC801Trace
open TenProjection
set_option maxRecDepth 8000
set_option linter.unusedVariables false
theorem rules18 (D : Diagram 3) : Input18 (value D) := by
  classical
  exact {
    c2707 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2708 := cutNP (fun h0 h1 => h1 h0.1)
    c2709 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2710 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2711 := cutNP (fun h0 h1 => h1 h0.1)
    c2712 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2713 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2714 := row3 D 6 5 (by decide)
    c2715 := cutNP (fun h0 h1 => h1 h0.1)
    c2718 := cutNP (fun h0 h1 => h1 h0.1)
    c2719 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2720 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2721 := cutNP (fun h0 h1 => h1 h0.1)
    c2722 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2723 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2724 := cutNP (fun h0 h1 => h1 h0.1)
    c2725 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2726 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2727 := cutNP (fun h0 h1 => h1 h0.1)
    c2728 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2729 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2730 := row3 D 6 7 (by decide)
    c2731 := cutNNN (fun h0 h1 h2 => PeerSix.capacityCut {0,1,2} (D.width 7) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩⟩))
    c2736 := cutNNN (fun h0 h1 h2 => PeerSix.capacityCut {0,3,4} (D.width 7) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩⟩))
    c2737 := cutNNN (fun h0 h1 h2 => PeerSix.capacityCut {1,2,3} (D.width 7) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩⟩))
    c2738 := cutNNN (fun h0 h1 h2 => PeerSix.capacityCut {1,2,4} (D.width 7) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩⟩))
    c2739 := cutNNN (fun h0 h1 h2 => PeerSix.capacityCut {1,3,4} (D.width 7) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩⟩))
    c2740 := cutNNN (fun h0 h1 h2 => PeerSix.capacityCut {2,3,4} (D.width 7) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩⟩))
    c2741 := cutNP (fun h0 h1 => h1 h0.1)
    c2742 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2744 := cutNP (fun h0 h1 => h1 h0.1)
    c2745 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2746 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2747 := cutNP (fun h0 h1 => h1 h0.1)
    c2748 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2749 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2750 := cutNP (fun h0 h1 => h1 h0.1)
    c2751 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2752 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2753 := cutNP (fun h0 h1 => h1 h0.1)
    c2754 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2755 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2756 := row3 D 7 0 (by decide)
    c2757 := cutNP (fun h0 h1 => h1 h0.1)
    c2758 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2760 := cutNP (fun h0 h1 => h1 h0.1)
    c2761 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2762 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2763 := cutNP (fun h0 h1 => h1 h0.1)
    c2764 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2765 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2766 := cutNP (fun h0 h1 => h1 h0.1)
    c2767 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2768 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2769 := cutNP (fun h0 h1 => h1 h0.1)
    c2770 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2771 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2772 := row3 D 7 1 (by decide)
    c2773 := cutNP (fun h0 h1 => h1 h0.1)
    c2774 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2776 := cutNP (fun h0 h1 => h1 h0.1)
    c2777 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2778 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2779 := cutNP (fun h0 h1 => h1 h0.1)
    c2780 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2781 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2782 := cutNP (fun h0 h1 => h1 h0.1)
    c2783 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2784 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2785 := cutNP (fun h0 h1 => h1 h0.1)
    c2786 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2787 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2788 := row3 D 7 2 (by decide)
    c2789 := cutNP (fun h0 h1 => h1 h0.1)
    c2790 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2792 := cutNP (fun h0 h1 => h1 h0.1)
    c2793 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2795 := cutNP (fun h0 h1 => h1 h0.1)
    c2796 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2797 := cutNP (fun h0 h1 => h1 h0.2.2)
  }
theorem rules19 (D : Diagram 3) : Input19 (value D) := by
  classical
  exact {
    c2798 := cutNP (fun h0 h1 => h1 h0.1)
    c2799 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2800 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2801 := cutNP (fun h0 h1 => h1 h0.1)
    c2802 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2803 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2804 := row3 D 7 3 (by decide)
    c2805 := cutNP (fun h0 h1 => h1 h0.1)
    c2808 := cutNP (fun h0 h1 => h1 h0.1)
    c2809 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2811 := cutNP (fun h0 h1 => h1 h0.1)
    c2812 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2813 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2814 := cutNP (fun h0 h1 => h1 h0.1)
    c2815 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2816 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2817 := cutNP (fun h0 h1 => h1 h0.1)
    c2818 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2819 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2820 := row3 D 7 4 (by decide)
    c2821 := cutNP (fun h0 h1 => h1 h0.1)
    c2822 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2824 := cutNP (fun h0 h1 => h1 h0.1)
    c2825 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2827 := cutNP (fun h0 h1 => h1 h0.1)
    c2828 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2829 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2830 := cutNP (fun h0 h1 => h1 h0.1)
    c2831 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2832 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2833 := cutNP (fun h0 h1 => h1 h0.1)
    c2834 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2835 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2836 := row3 D 7 5 (by decide)
    c2837 := cutNP (fun h0 h1 => h1 h0.1)
    c2838 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2840 := cutNP (fun h0 h1 => h1 h0.1)
    c2841 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2843 := cutNP (fun h0 h1 => h1 h0.1)
    c2844 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2845 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2846 := cutNP (fun h0 h1 => h1 h0.1)
    c2847 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2848 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2849 := cutNP (fun h0 h1 => h1 h0.1)
    c2850 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2851 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2852 := row3 D 7 6 (by decide)
    c2853 := cutNP (fun h0 h1 => h1 (D.lex 0 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c2854 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 0 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2855 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 0 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2857 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 0 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2858 := cutNNPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 0 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2860 := cutNP (fun h0 h1 => h1 (D.lex 1 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c2861 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 1 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2862 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 1 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2864 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 1 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2865 := cutNNPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 1 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2867 := cutNP (fun h0 h1 => h1 (D.lex 2 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c2868 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 2 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2869 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 2 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2871 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 2 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2872 := cutNNPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 2 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2874 := cutNP (fun h0 h1 => h1 (D.lex 3 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c2875 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 3 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2876 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 3 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2877 := cutPPPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 3 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2878 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 3 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2879 := cutNNPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 3 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2881 := cutNP (fun h0 h1 => h1 (D.lex 4 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c2882 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 4 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2884 := cutPPPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 4 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2885 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 4 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2888 := cutNP (fun h0 h1 => h1 (D.lex 5 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c2889 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 5 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2891 := cutPPPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 5 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2892 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 5 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2895 := cutNP (fun h0 h1 => h1 (D.lex 6 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c2896 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 6 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2898 := cutPPPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 6 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
  }

end Cached8101.TC801Trace
