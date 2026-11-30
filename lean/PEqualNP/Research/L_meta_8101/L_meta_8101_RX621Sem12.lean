import PEqualNP.Research.L_meta_8101.L_meta_8101_RX621Value
namespace Cached8101.RX621Trace
open RecipSix
set_option maxRecDepth 8000
set_option linter.unusedVariables false
theorem rules24 (D : Diagram false true) : Input24 (value D) := by
  classical
  exact {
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
    c3149 := cutPPNNNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 4 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun _ => h5,fun _ => h4⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c3170 := fun h => (Finset.notMem_empty _ (α:=P)) (by simpa only [(D.missing rfl).1] using (show 0∈D.hold 4 from h))
    c3171 := fun h => (Finset.notMem_empty _ (α:=P)) (by simpa only [(D.missing rfl).2] using (show 0∈D.miss 4 from h))
    c3172 := fun h => (Finset.notMem_empty _ (α:=P)) (by simpa only [(D.missing rfl).1] using (show 1∈D.hold 4 from h))
    c3173 := fun h => (Finset.notMem_empty _ (α:=P)) (by simpa only [(D.missing rfl).2] using (show 1∈D.miss 4 from h))
    c3174 := fun h => (Finset.notMem_empty _ (α:=P)) (by simpa only [(D.missing rfl).1] using (show 2∈D.hold 4 from h))
    c3175 := fun h => (Finset.notMem_empty _ (α:=P)) (by simpa only [(D.missing rfl).2] using (show 2∈D.miss 4 from h))
    c3176 := fun h => (Finset.notMem_empty _ (α:=P)) (by simpa only [(D.missing rfl).1] using (show 3∈D.hold 4 from h))
    c3177 := fun h => (Finset.notMem_empty _ (α:=P)) (by simpa only [(D.missing rfl).2] using (show 3∈D.miss 4 from h))
    c3178 := fun h => (Finset.notMem_empty _ (α:=P)) (by simpa only [(D.missing rfl).1] using (show 4∈D.hold 4 from h))
    c3179 := fun h => (Finset.notMem_empty _ (α:=P)) (by simpa only [(D.missing rfl).2] using (show 4∈D.miss 4 from h))
    c3180 := fun h => (Finset.notMem_empty _ (α:=P)) (by simpa only [(D.missing rfl).1] using (show 5∈D.hold 4 from h))
    c3181 := fun h => (Finset.notMem_empty _ (α:=P)) (by simpa only [(D.missing rfl).2] using (show 5∈D.miss 4 from h))
    c3182 := fun h => (Finset.notMem_empty _ (α:=P)) (by simpa only [(D.missing rfl).1] using (show 6∈D.hold 4 from h))
    c3183 := fun h => (Finset.notMem_empty _ (α:=P)) (by simpa only [(D.missing rfl).2] using (show 6∈D.miss 4 from h))
  }

end Cached8101.RX621Trace
