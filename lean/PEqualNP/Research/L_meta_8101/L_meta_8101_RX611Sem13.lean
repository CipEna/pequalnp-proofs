import PEqualNP.Research.L_meta_8101.L_meta_8101_RX611Value
namespace Cached8101.RX611Trace
open RecipSix
set_option maxRecDepth 8000
set_option linter.unusedVariables false
theorem rules26 (D : Diagram true true) : Input26 (value D) := by
  classical
  exact {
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
    c2913 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2914 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2915 := cutNP (fun h0 h1 => h1 h0.1)
    c2916 := cutNN (fun h0 h1 => h0.2.1 h1)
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
    c2931 := cutNP (fun h0 h1 => h1 h0.1)
    c2932 := cutNN (fun h0 h1 => h0.2.1 h1)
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
    c2947 := cutNP (fun h0 h1 => h1 h0.1)
    c2948 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2949 := cutNP (fun h0 h1 => h1 h0.2.2)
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
    c2963 := cutNP (fun h0 h1 => h1 h0.1)
    c2964 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2965 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2966 := RecipSix.row D 7 3 (by decide)
    c2967 := cutNP (fun h0 h1 => h1 h0.1)
    c2969 := cutNP (fun h0 h1 => h1 h0.2.2)
  }
theorem rules27 (D : Diagram true true) : Input27 (value D) := by
  classical
  exact {
    c2970 := cutNP (fun h0 h1 => h1 h0.1)
    c2971 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2972 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2973 := cutNP (fun h0 h1 => h1 h0.1)
    c2974 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2975 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2976 := cutNP (fun h0 h1 => h1 h0.1)
    c2977 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2978 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2979 := cutNP (fun h0 h1 => h1 h0.1)
    c2980 := cutNN (fun h0 h1 => h0.2.1 h1)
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
    c2996 := cutNN (fun h0 h1 => h0.2.1 h1)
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
    c3011 := cutNP (fun h0 h1 => h1 h0.1)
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
    c3038 := cutNNPPPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 0 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c3039 := cutNNPPPPNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 0 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun _ => h7,fun _ => h6⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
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
    c3052 := cutNNNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 1 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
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
    c3058 := cutNNPPNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 1 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun _ => h5,fun _ => h4⟩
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
    c3069 := cutNNPPPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 1 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c3073 := cutNNNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 1 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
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
    c3079 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 2 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c3080 := cutPPPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 2 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c3081 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 2 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c3082 := cutNNPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 2 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c3084 := cutPPPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 2 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3085 := cutPPPPNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 2 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun _ => h5,fun _ => h4⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3086 := cutPPNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 2 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3088 := cutNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 2 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3089 := cutNNPPNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 2 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun _ => h5,fun _ => h4⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3094 := cutPPPPNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 2 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun _ => h5,fun _ => h4⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c3096 := cutPPNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 2 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c3097 := cutPPNNPPNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 2 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun _ => h7,fun _ => h6⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c3100 := cutNNPPPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 2 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
  }

end Cached8101.RX611Trace
