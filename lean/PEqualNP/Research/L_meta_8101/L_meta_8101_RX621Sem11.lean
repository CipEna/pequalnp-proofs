import PEqualNP.Research.L_meta_8101.L_meta_8101_RX621Value
namespace Cached8101.RX621Trace
open RecipSix
set_option maxRecDepth 8000
set_option linter.unusedVariables false
theorem rules22 (D : Diagram false true) : Input22 (value D) := by
  classical
  exact {
    c2847 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2848 := RecipSix.row D 6 5 (by decide)
    c2849 := cutNP (fun h0 h1 => h1 h0.1)
    c2850 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2851 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2852 := cutNP (fun h0 h1 => h1 h0.1)
    c2853 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2854 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2855 := cutNP (fun h0 h1 => h1 h0.1)
    c2856 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2857 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2858 := cutNP (fun h0 h1 => h1 h0.1)
    c2859 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2860 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2861 := cutNP (fun h0 h1 => h1 h0.1)
    c2864 := RecipSix.row D 6 7 (by decide)
    c2865 := cutNNN (fun h0 h1 h2 => PeerSix.capacityCut {0,1,2} (D.width 7) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩⟩))
    c2868 := cutNNN (fun h0 h1 h2 => PeerSix.capacityCut {0,2,3} (D.width 7) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩⟩))
    c2871 := cutNNN (fun h0 h1 h2 => PeerSix.capacityCut {1,2,3} (D.width 7) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩⟩))
    c2875 := cutNN (fun h0 h1 => PeerSix.capacityCut {0,1} (D.ownCap rfl 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2876 := cutNN (fun h0 h1 => PeerSix.capacityCut {0,2} (D.ownCap rfl 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2877 := cutNN (fun h0 h1 => PeerSix.capacityCut {0,3} (D.ownCap rfl 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2878 := cutNN (fun h0 h1 => PeerSix.capacityCut {0,4} (D.ownCap rfl 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2879 := cutNN (fun h0 h1 => PeerSix.capacityCut {0,5} (D.ownCap rfl 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2880 := cutNN (fun h0 h1 => PeerSix.capacityCut {0,6} (D.ownCap rfl 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2882 := cutNN (fun h0 h1 => PeerSix.capacityCut {1,2} (D.ownCap rfl 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2883 := cutNN (fun h0 h1 => PeerSix.capacityCut {1,3} (D.ownCap rfl 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2884 := cutNN (fun h0 h1 => PeerSix.capacityCut {1,4} (D.ownCap rfl 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2885 := cutNN (fun h0 h1 => PeerSix.capacityCut {1,5} (D.ownCap rfl 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2886 := cutNN (fun h0 h1 => PeerSix.capacityCut {1,6} (D.ownCap rfl 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2888 := cutNN (fun h0 h1 => PeerSix.capacityCut {2,3} (D.ownCap rfl 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2889 := cutNN (fun h0 h1 => PeerSix.capacityCut {2,4} (D.ownCap rfl 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2890 := cutNN (fun h0 h1 => PeerSix.capacityCut {2,5} (D.ownCap rfl 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2891 := cutNN (fun h0 h1 => PeerSix.capacityCut {2,6} (D.ownCap rfl 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2893 := cutNN (fun h0 h1 => PeerSix.capacityCut {3,4} (D.ownCap rfl 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2894 := cutNN (fun h0 h1 => PeerSix.capacityCut {3,5} (D.ownCap rfl 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2895 := cutNN (fun h0 h1 => PeerSix.capacityCut {3,6} (D.ownCap rfl 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2897 := cutNN (fun h0 h1 => PeerSix.capacityCut {4,5} (D.ownCap rfl 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2898 := cutNN (fun h0 h1 => PeerSix.capacityCut {4,6} (D.ownCap rfl 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2900 := cutNN (fun h0 h1 => PeerSix.capacityCut {5,6} (D.ownCap rfl 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c2903 := cutNP (fun h0 h1 => h1 h0.1)
    c2904 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2905 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2906 := cutNP (fun h0 h1 => h1 h0.1)
    c2907 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2908 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2909 := cutNP (fun h0 h1 => h1 h0.1)
    c2910 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2911 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2912 := cutNP (fun h0 h1 => h1 h0.1)
    c2914 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2917 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2918 := RecipSix.row D 7 0 (by decide)
    c2919 := cutNP (fun h0 h1 => h1 h0.1)
    c2920 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2921 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2922 := cutNP (fun h0 h1 => h1 h0.1)
    c2923 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2924 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2925 := cutNP (fun h0 h1 => h1 h0.1)
    c2926 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2927 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2928 := cutNP (fun h0 h1 => h1 h0.1)
    c2929 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2930 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2933 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2934 := RecipSix.row D 7 1 (by decide)
    c2935 := cutNP (fun h0 h1 => h1 h0.1)
    c2936 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2937 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2938 := cutNP (fun h0 h1 => h1 h0.1)
    c2939 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2940 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2941 := cutNP (fun h0 h1 => h1 h0.1)
    c2942 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2943 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2944 := cutNP (fun h0 h1 => h1 h0.1)
    c2945 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2946 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2949 := cutNP (fun h0 h1 => h1 h0.2.2)
  }
theorem rules23 (D : Diagram false true) : Input23 (value D) := by
  classical
  exact {
    c2950 := RecipSix.row D 7 2 (by decide)
    c2951 := cutNP (fun h0 h1 => h1 h0.1)
    c2952 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2953 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2954 := cutNP (fun h0 h1 => h1 h0.1)
    c2955 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2956 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2957 := cutNP (fun h0 h1 => h1 h0.1)
    c2958 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2959 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2960 := cutNP (fun h0 h1 => h1 h0.1)
    c2961 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2962 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2965 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2966 := RecipSix.row D 7 3 (by decide)
    c2967 := cutNP (fun h0 h1 => h1 h0.1)
    c2968 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2969 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2970 := cutNP (fun h0 h1 => h1 h0.1)
    c2971 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2972 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2973 := cutNP (fun h0 h1 => h1 h0.1)
    c2974 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2975 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2976 := cutNP (fun h0 h1 => h1 h0.1)
    c2977 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2978 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2981 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2982 := RecipSix.row D 7 4 (by decide)
    c2983 := cutNP (fun h0 h1 => h1 h0.1)
    c2985 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2986 := cutNP (fun h0 h1 => h1 h0.1)
    c2987 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2988 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2989 := cutNP (fun h0 h1 => h1 h0.1)
    c2990 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2991 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2992 := cutNP (fun h0 h1 => h1 h0.1)
    c2993 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2994 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2997 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2998 := RecipSix.row D 7 5 (by decide)
    c2999 := cutNP (fun h0 h1 => h1 h0.1)
    c3000 := cutNN (fun h0 h1 => h0.2.1 h1)
    c3001 := cutNP (fun h0 h1 => h1 h0.2.2)
    c3002 := cutNP (fun h0 h1 => h1 h0.1)
    c3003 := cutNN (fun h0 h1 => h0.2.1 h1)
    c3004 := cutNP (fun h0 h1 => h1 h0.2.2)
    c3005 := cutNP (fun h0 h1 => h1 h0.1)
    c3006 := cutNN (fun h0 h1 => h0.2.1 h1)
    c3007 := cutNP (fun h0 h1 => h1 h0.2.2)
    c3008 := cutNP (fun h0 h1 => h1 h0.1)
    c3009 := cutNN (fun h0 h1 => h0.2.1 h1)
    c3010 := cutNP (fun h0 h1 => h1 h0.2.2)
    c3013 := cutNP (fun h0 h1 => h1 h0.2.2)
    c3014 := RecipSix.row D 7 6 (by decide)
    c3015 := cutNP (fun h0 h1 => h1 (D.lex 0 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c3016 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 0 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c3017 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 0 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c3018 := cutPPPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 0 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c3019 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 0 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c3020 := cutNNPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 0 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c3022 := cutPPPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 0 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3023 := cutPPPPNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 0 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun _ => h5,fun _ => h4⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3024 := cutPPNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 0 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3026 := cutNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 0 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3028 := cutNNNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 0 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3046 := cutNP (fun h0 h1 => h1 (D.lex 1 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c3047 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 1 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c3048 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 1 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c3049 := cutPPPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 1 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c3050 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 1 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c3051 := cutNNPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 1 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c3053 := cutPPPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 1 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3054 := cutPPPPNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 1 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun _ => h5,fun _ => h4⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3055 := cutPPNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 1 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3057 := cutNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 1 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3059 := cutNNNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 1 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3077 := cutNP (fun h0 h1 => h1 (D.lex 2 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c3078 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 2 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
  }

end Cached8101.RX621Trace
