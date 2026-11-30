import PEqualNP.Research.L_meta_8101.L_meta_8101_RX611Value
namespace Cached8101.RX611Trace
open RecipSix
set_option maxRecDepth 8000
set_option linter.unusedVariables false
theorem rules28 (D : Diagram true true) : Input28 (value D) := by
  classical
  exact {
    c3108 := cutNP (fun h0 h1 => h1 (D.lex 3 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c3109 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 3 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c3110 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 3 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c3111 := cutPPPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 3 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c3112 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 3 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c3113 := cutNNPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 3 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c3115 := cutPPPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 3 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3116 := cutPPPPNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 3 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun _ => h5,fun _ => h4⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3117 := cutPPNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 3 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3119 := cutNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 3 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3124 := cutPPPPPPNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 3 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun _ => h7,fun _ => h6⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c3125 := cutPPPPNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 3 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun _ => h5,fun _ => h4⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c3127 := cutPPNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 3 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c3128 := cutPPNNPPNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 3 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun _ => h7,fun _ => h6⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c3131 := cutNNPPPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 3 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c3139 := cutNP (fun h0 h1 => h1 (D.lex 4 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c3140 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 4 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c3141 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 4 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c3142 := cutPPPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 4 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c3143 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 4 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c3144 := cutNNPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 4 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c3145 := cutNNNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 4 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c3146 := cutPPPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 4 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3147 := cutPPPPNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 4 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun _ => h5,fun _ => h4⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3148 := cutPPNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 4 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3152 := cutNNNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 4 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3155 := cutPPPPPPNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 4 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun _ => h7,fun _ => h6⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c3156 := cutPPPPNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 4 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun _ => h5,fun _ => h4⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c3158 := cutPPNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 4 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c3163 := cutNNPPPPNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 4 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun _ => h7,fun _ => h6⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c3166 := cutNNNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 4 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c3226 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,2,3,4} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3227 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,2,3,5} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3228 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,2,3,6} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3229 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,2,3,7} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3230 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,2,3,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3231 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,2,4,5} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3232 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,2,4,6} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3233 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,2,4,7} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3234 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,2,4,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3235 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,2,5,6} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3236 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,2,5,7} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3237 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,2,5,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3238 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,2,6,7} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3239 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,2,6,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3240 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,2,7,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3241 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,3,4,5} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3243 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,3,4,7} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3244 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,3,4,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3246 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,3,5,7} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3247 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,3,5,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3248 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,3,6,7} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3249 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,3,6,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3250 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,3,7,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3252 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,4,5,7} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3253 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,4,5,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3254 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,4,6,7} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3255 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,4,6,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3256 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,4,7,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3257 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,5,6,7} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3258 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,5,6,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3259 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,5,7,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3260 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {1,6,7,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3261 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,3,4,5} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3263 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,3,4,7} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3264 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,3,4,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3266 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,3,5,7} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3267 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,3,5,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3268 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,3,6,7} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3269 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,3,6,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3270 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,3,7,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3272 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,4,5,7} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3273 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,4,5,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3276 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,4,7,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3279 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,5,7,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3282 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {3,4,5,7} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3283 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {3,4,5,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3286 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {3,4,7,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3289 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {3,5,7,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3290 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {3,6,7,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
  }
theorem rules29 (D : Diagram true true) : Input29 (value D) := by
  classical
  exact {
    c3292 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {4,5,6,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3293 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {4,5,7,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3294 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {4,6,7,8} (D.dual rfl 0 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3317 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,2,3,4} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3318 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,2,3,5} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3319 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,2,3,6} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3320 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,2,3,7} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3321 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,2,3,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3322 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,2,4,5} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3323 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,2,4,6} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3324 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,2,4,7} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3325 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,2,4,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3327 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,2,5,7} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3328 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,2,5,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3329 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,2,6,7} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3330 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,2,6,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3331 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,2,7,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3332 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,3,4,5} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3334 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,3,4,7} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3335 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,3,4,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3337 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,3,5,7} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3338 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,3,5,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3339 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,3,6,7} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3340 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,3,6,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3341 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,3,7,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3343 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,4,5,7} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3344 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,4,5,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3345 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,4,6,7} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3346 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,4,6,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3347 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,4,7,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3348 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,5,6,7} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3349 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,5,6,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3350 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,5,7,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3351 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,6,7,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3387 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,3,4,5} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3388 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,3,4,6} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3389 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,3,4,7} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3390 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,3,4,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3391 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,3,5,6} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3392 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,3,5,7} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3393 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,3,5,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3394 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,3,6,7} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3395 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,3,6,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3396 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,3,7,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3397 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,4,5,6} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3398 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,4,5,7} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3399 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,4,5,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3400 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,4,6,7} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3401 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,4,6,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3402 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,4,7,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3403 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,5,6,7} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3404 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,5,6,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3405 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,5,7,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3406 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {2,6,7,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3407 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {3,4,5,6} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3408 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {3,4,5,7} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3409 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {3,4,5,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3415 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {3,5,7,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3418 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {4,5,6,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3419 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {4,5,7,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3421 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {5,6,7,8} (D.dual rfl 1 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3428 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,3,4} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3429 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,3,5} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3430 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,3,6} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3431 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,3,7} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3432 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,3,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3433 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,4,5} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3435 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,4,7} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3436 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,4,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3437 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,5,6} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3438 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,5,7} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3439 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,5,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3440 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,6,7} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3441 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,6,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3442 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,1,7,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3458 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,3,4,5} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3459 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,3,4,6} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3460 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,3,4,7} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3461 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,3,4,8} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
    c3462 := cutNNNN (fun h0 h1 h2 h3 => PeerSix.capacityCut {0,3,5,6} (D.dual rfl 2 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩))
  }

end Cached8101.RX611Trace
