import PEqualNP.Research.L_meta_8101.L_meta_8101_ER611Value
namespace Cached8101.ER611Trace
open PeerSix
set_option maxRecDepth 8000
set_option linter.unusedVariables false
theorem rules14 (D : Diagram) : Input14 (value D) := by
  classical
  exact {
    c3007 := cutNNN (fun h0 h1 h2 => capacityCut {1,3,4} (D.width 5 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩⟩))
    c3010 := cutNNN (fun h0 h1 h2 => capacityCut {2,3,4} (D.width 5 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩⟩))
    c3011 := cutNNN (fun h0 h1 h2 => capacityCut {2,3,5} (D.width 5 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩⟩))
    c3012 := cutNNN (fun h0 h1 h2 => capacityCut {2,4,5} (D.width 5 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩⟩))
    c3013 := cutNNN (fun h0 h1 h2 => capacityCut {3,4,5} (D.width 5 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩⟩))
    c3014 := cutNP (fun h0 h1 => h1 h0.1)
    c3017 := cutNP (fun h0 h1 => h1 h0.1)
    c3018 := cutNN (fun h0 h1 => h0.2.1 h1)
    c3020 := cutNP (fun h0 h1 => h1 h0.1)
    c3021 := cutNN (fun h0 h1 => h0.2.1 h1)
    c3022 := cutNP (fun h0 h1 => h1 h0.2.2)
    c3023 := cutNP (fun h0 h1 => h1 h0.1)
    c3024 := cutNN (fun h0 h1 => h0.2.1 h1)
    c3025 := cutNP (fun h0 h1 => h1 h0.2.2)
    c3026 := cutNP (fun h0 h1 => h1 h0.1)
    c3027 := cutNN (fun h0 h1 => h0.2.1 h1)
    c3028 := cutNP (fun h0 h1 => h1 h0.2.2)
    c3029 := cutNP (fun h0 h1 => h1 h0.1)
    c3030 := cutNP (fun h0 h1 => h1 h0.2.1)
    c3031 := cutNN (fun h0 h1 => h0.2.2 h1)
    c3032 := row D 5 0 (by decide) (by decide)
    c3033 := cutNP (fun h0 h1 => h1 h0.1)
    c3036 := cutNP (fun h0 h1 => h1 h0.1)
    c3039 := cutNP (fun h0 h1 => h1 h0.1)
    c3041 := cutNP (fun h0 h1 => h1 h0.2.2)
    c3042 := cutNP (fun h0 h1 => h1 h0.1)
    c3043 := cutNN (fun h0 h1 => h0.2.1 h1)
    c3044 := cutNP (fun h0 h1 => h1 h0.2.2)
    c3045 := cutNP (fun h0 h1 => h1 h0.1)
    c3046 := cutNN (fun h0 h1 => h0.2.1 h1)
    c3047 := cutNP (fun h0 h1 => h1 h0.2.2)
    c3048 := cutNP (fun h0 h1 => h1 h0.1)
    c3049 := cutNP (fun h0 h1 => h1 h0.2.1)
    c3050 := cutNN (fun h0 h1 => h0.2.2 h1)
    c3051 := row D 5 1 (by decide) (by decide)
    c3052 := cutNP (fun h0 h1 => h1 h0.1)
    c3055 := cutNP (fun h0 h1 => h1 h0.1)
    c3056 := cutNN (fun h0 h1 => h0.2.1 h1)
    c3057 := cutNP (fun h0 h1 => h1 h0.2.2)
    c3058 := cutNP (fun h0 h1 => h1 h0.1)
    c3059 := cutNN (fun h0 h1 => h0.2.1 h1)
    c3060 := cutNP (fun h0 h1 => h1 h0.2.2)
    c3061 := cutNP (fun h0 h1 => h1 h0.1)
    c3062 := cutNN (fun h0 h1 => h0.2.1 h1)
    c3063 := cutNP (fun h0 h1 => h1 h0.2.2)
    c3064 := cutNP (fun h0 h1 => h1 h0.1)
    c3066 := cutNP (fun h0 h1 => h1 h0.2.2)
    c3067 := cutNP (fun h0 h1 => h1 h0.1)
    c3068 := cutNP (fun h0 h1 => h1 h0.2.1)
    c3069 := cutNN (fun h0 h1 => h0.2.2 h1)
    c3070 := row D 5 2 (by decide) (by decide)
    c3071 := cutNP (fun h0 h1 => h1 h0.1)
    c3074 := cutNP (fun h0 h1 => h1 h0.1)
    c3075 := cutNN (fun h0 h1 => h0.2.1 h1)
    c3077 := cutNP (fun h0 h1 => h1 h0.1)
    c3078 := cutNN (fun h0 h1 => h0.2.1 h1)
    c3079 := cutNP (fun h0 h1 => h1 h0.2.2)
    c3080 := cutNP (fun h0 h1 => h1 h0.1)
    c3081 := cutNN (fun h0 h1 => h0.2.1 h1)
    c3082 := cutNP (fun h0 h1 => h1 h0.2.2)
    c3083 := cutNP (fun h0 h1 => h1 h0.1)
    c3084 := cutNN (fun h0 h1 => h0.2.1 h1)
    c3085 := cutNP (fun h0 h1 => h1 h0.2.2)
    c3086 := cutNP (fun h0 h1 => h1 h0.1)
    c3087 := cutNP (fun h0 h1 => h1 h0.2.1)
    c3088 := cutNN (fun h0 h1 => h0.2.2 h1)
    c3089 := row D 5 3 (by decide) (by decide)
    c3090 := cutNP (fun h0 h1 => h1 h0.1)
    c3093 := cutNP (fun h0 h1 => h1 h0.1)
    c3094 := cutNN (fun h0 h1 => h0.2.1 h1)
    c3095 := cutNP (fun h0 h1 => h1 h0.2.2)
    c3096 := cutNP (fun h0 h1 => h1 h0.1)
    c3097 := cutNN (fun h0 h1 => h0.2.1 h1)
    c3098 := cutNP (fun h0 h1 => h1 h0.2.2)
    c3099 := cutNP (fun h0 h1 => h1 h0.1)
    c3100 := cutNN (fun h0 h1 => h0.2.1 h1)
    c3101 := cutNP (fun h0 h1 => h1 h0.2.2)
    c3102 := cutNP (fun h0 h1 => h1 h0.1)
    c3103 := cutNN (fun h0 h1 => h0.2.1 h1)
    c3104 := cutNP (fun h0 h1 => h1 h0.2.2)
  }
theorem rules15 (D : Diagram) : Input15 (value D) := by
  classical
  exact {
    c3105 := cutNP (fun h0 h1 => h1 h0.1)
    c3106 := cutNP (fun h0 h1 => h1 h0.2.1)
    c3107 := cutNN (fun h0 h1 => h0.2.2 h1)
    c3108 := row D 5 4 (by decide) (by decide)
    c3109 := cutNP (fun h0 h1 => h1 h0.1)
    c3112 := cutNP (fun h0 h1 => h1 h0.1)
    c3115 := cutNP (fun h0 h1 => h1 h0.1)
    c3117 := cutNP (fun h0 h1 => h1 h0.2.2)
    c3118 := cutNP (fun h0 h1 => h1 h0.1)
    c3120 := cutNP (fun h0 h1 => h1 h0.2.2)
    c3121 := cutNP (fun h0 h1 => h1 h0.1)
    c3123 := cutNP (fun h0 h1 => h1 h0.2.2)
    c3124 := cutNP (fun h0 h1 => h1 h0.1)
    c3125 := cutNP (fun h0 h1 => h1 h0.2.1)
    c3127 := row D 5 6 (by decide) (by decide)
    c3128 := cutNP (fun h0 h1 => h1 h0.1)
    c3131 := cutNP (fun h0 h1 => h1 h0.1)
    c3133 := cutNP (fun h0 h1 => h1 h0.2.2)
    c3134 := cutNP (fun h0 h1 => h1 h0.1)
    c3136 := cutNP (fun h0 h1 => h1 h0.2.2)
    c3137 := cutNP (fun h0 h1 => h1 h0.1)
    c3139 := cutNP (fun h0 h1 => h1 h0.2.2)
    c3140 := cutNP (fun h0 h1 => h1 h0.1)
    c3142 := cutNP (fun h0 h1 => h1 h0.2.2)
    c3143 := cutNP (fun h0 h1 => h1 h0.1)
    c3144 := cutNP (fun h0 h1 => h1 h0.2.1)
    c3146 := row D 5 7 (by decide) (by decide)
    c3147 := cutPNN (fun h0 h1 h2 => capacityCut {0,1} (D.onlyOne h0) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h1,h2⟩))
    c3148 := cutPNN (fun h0 h1 h2 => capacityCut {0,2} (D.onlyOne h0) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h1,h2⟩))
    c3149 := cutPNN (fun h0 h1 h2 => capacityCut {0,3} (D.onlyOne h0) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h1,h2⟩))
    c3154 := cutPNN (fun h0 h1 h2 => capacityCut {1,2} (D.onlyOne h0) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h1,h2⟩))
    c3155 := cutPNN (fun h0 h1 h2 => capacityCut {1,3} (D.onlyOne h0) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h1,h2⟩))
    c3160 := cutPNN (fun h0 h1 h2 => capacityCut {2,3} (D.onlyOne h0) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h1,h2⟩))
    c3162 := cutPNN (fun h0 h1 h2 => capacityCut {2,5} (D.onlyOne h0) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h1,h2⟩))
    c3165 := cutPNN (fun h0 h1 h2 => capacityCut {3,4} (D.onlyOne h0) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h1,h2⟩))
    c3166 := cutPNN (fun h0 h1 h2 => capacityCut {3,5} (D.onlyOne h0) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h1,h2⟩))
    c3175 := cutNP (fun h0 h1 => h1 (D.lex 0 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c3176 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 0 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c3177 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 0 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c3179 := cutNNPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 0 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c3185 := cutNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 0 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3197 := cutNNPPPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 0 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c3201 := cutPPNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 0 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c3206 := cutNP (fun h0 h1 => h1 (D.lex 1 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c3207 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 1 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c3208 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 1 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c3210 := cutNNPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 1 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c3211 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 1 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c3212 := cutPPPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 1 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c3216 := cutNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 1 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3218 := cutPPNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 1 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3228 := cutNNPPPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 1 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c3232 := cutPPNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 1 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c3237 := cutNP (fun h0 h1 => h1 (D.lex 2 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c3239 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 2 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c3242 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 2 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c3243 := cutPPPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 2 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c3249 := cutPPNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 2 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3263 := cutPPNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 2 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c3268 := cutNP (fun h0 h1 => h1 (D.lex 3 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c3270 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 3 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c3273 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 3 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c3274 := cutPPPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 3 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c3280 := cutPPNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 3 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3282 := cutPPPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 3 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3294 := cutPPNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 3 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c3299 := cutNP (fun h0 h1 => h1 (D.lex 4 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c3301 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 4 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c3304 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 4 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c3305 := cutPPPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 4 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c3311 := cutPPNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 4 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3313 := cutPPPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 4 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3325 := cutPPNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 4 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c3329 := cutPPPPPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 4 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
  }

end Cached8101.ER611Trace
