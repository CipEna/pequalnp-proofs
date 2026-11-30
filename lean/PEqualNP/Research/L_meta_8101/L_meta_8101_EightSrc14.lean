import PEqualNP.Research.L_meta_8101.L_meta_8101_EightVal
namespace Cached8101.EightSquare
set_option linter.unusedVariables false
theorem group56 (m : Model) (pick : Bool → Fin 4 → Fin 4) (h : Ordered m pick) : Input56 (value m pick) := by
  classical
  exact {
    c7436 := if e : good m true 7 7 0 then (if ht : m.client true 3 0 then Or.inr (Or.inr (e.2.2 3 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c7437 := if e : good m true 7 7 0 then (if ht : m.client true 4 0 then Or.inr (Or.inr (e.2.2 4 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c7438 := if e : good m true 7 7 0 then (if ht : m.client true 5 0 then Or.inr (Or.inr (e.2.2 5 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c7439 := if e : good m true 7 7 0 then (if ht : m.client true 6 0 then Or.inr (Or.inr (e.2.2 6 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c7440 := if e : good m true 7 7 1 then Or.inr e.1 else Or.inl e
    c7441 := if e : good m true 7 7 1 then (if ht : m.client true 0 1 then Or.inr (Or.inr (e.2.2 0 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c7442 := if e : good m true 7 7 1 then (if ht : m.client true 1 1 then Or.inr (Or.inr (e.2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c7443 := if e : good m true 7 7 1 then (if ht : m.client true 2 1 then Or.inr (Or.inr (e.2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c7444 := if e : good m true 7 7 1 then (if ht : m.client true 3 1 then Or.inr (Or.inr (e.2.2 3 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c7445 := if e : good m true 7 7 1 then (if ht : m.client true 4 1 then Or.inr (Or.inr (e.2.2 4 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c7446 := if e : good m true 7 7 1 then (if ht : m.client true 5 1 then Or.inr (Or.inr (e.2.2 5 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c7447 := if e : good m true 7 7 1 then (if ht : m.client true 6 1 then Or.inr (Or.inr (e.2.2 6 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c7448 := if e : good m true 7 7 2 then Or.inr e.1 else Or.inl e
    c7449 := if e : good m true 7 7 2 then (if ht : m.client true 0 2 then Or.inr (Or.inr (e.2.2 0 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c7450 := if e : good m true 7 7 2 then (if ht : m.client true 1 2 then Or.inr (Or.inr (e.2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c7451 := if e : good m true 7 7 2 then (if ht : m.client true 2 2 then Or.inr (Or.inr (e.2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c7452 := if e : good m true 7 7 2 then (if ht : m.client true 3 2 then Or.inr (Or.inr (e.2.2 3 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c7453 := if e : good m true 7 7 2 then (if ht : m.client true 4 2 then Or.inr (Or.inr (e.2.2 4 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c7454 := if e : good m true 7 7 2 then (if ht : m.client true 5 2 then Or.inr (Or.inr (e.2.2 5 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c7455 := if e : good m true 7 7 2 then (if ht : m.client true 6 2 then Or.inr (Or.inr (e.2.2 6 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c7456 := if e : m.client false 7 3 then (Or.elim (fourList (h.rules.untagged true 3 7 e)) (fun h => (Or.inr (Or.inl h))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr h)))) (fun tail => (False.elim (tail.2.1 rfl)))))))) else Or.inl e
    c7463 := by
      by_cases e : pick false 0 = 1
      · obtain ⟨t,lt,vt⟩ := h.previous false 0 0 (by rw [e]; decide)
        fin_cases t
        · exact ((by decide : ¬ ((0 : Fin 4) < 0)) lt).elim
        · exact ((by decide : ¬ ((1 : Fin 4) < 0)) lt).elim
        · exact ((by decide : ¬ ((2 : Fin 4) < 0)) lt).elim
        · exact ((by decide : ¬ ((3 : Fin 4) < 0)) lt).elim
      · exact e
    c7464 := by
      by_cases e : pick false 0 = 2
      · obtain ⟨t,lt,vt⟩ := h.previous false 0 1 (by rw [e]; decide)
        fin_cases t
        · exact ((by decide : ¬ ((0 : Fin 4) < 0)) lt).elim
        · exact ((by decide : ¬ ((1 : Fin 4) < 0)) lt).elim
        · exact ((by decide : ¬ ((2 : Fin 4) < 0)) lt).elim
        · exact ((by decide : ¬ ((3 : Fin 4) < 0)) lt).elim
      · exact e
    c7465 := by
      by_cases e : pick false 0 = 3
      · obtain ⟨t,lt,vt⟩ := h.previous false 0 2 (by rw [e]; decide)
        fin_cases t
        · exact ((by decide : ¬ ((0 : Fin 4) < 0)) lt).elim
        · exact ((by decide : ¬ ((1 : Fin 4) < 0)) lt).elim
        · exact ((by decide : ¬ ((2 : Fin 4) < 0)) lt).elim
        · exact ((by decide : ¬ ((3 : Fin 4) < 0)) lt).elim
      · exact e
    c7466 := if ha : pick false 1 = 0 then Or.inr (fun hb => (by decide : (0:Fin 4) ≠ 1) (ha.symm.trans hb)) else Or.inl ha
    c7473 := by
      by_cases e : pick false 1 = 2
      · obtain ⟨t,lt,vt⟩ := h.previous false 1 1 (by rw [e]; decide)
        fin_cases t
        · exact (Or.inr (Fin.ext vt))
        · exact ((by decide : ¬ ((1 : Fin 4) < 1)) lt).elim
        · exact ((by decide : ¬ ((2 : Fin 4) < 1)) lt).elim
        · exact ((by decide : ¬ ((3 : Fin 4) < 1)) lt).elim
      · exact (Or.inl e)
    c7474 := by
      by_cases e : pick false 1 = 3
      · obtain ⟨t,lt,vt⟩ := h.previous false 1 2 (by rw [e]; decide)
        fin_cases t
        · exact (Or.inr (Fin.ext vt))
        · exact ((by decide : ¬ ((1 : Fin 4) < 1)) lt).elim
        · exact ((by decide : ¬ ((2 : Fin 4) < 1)) lt).elim
        · exact ((by decide : ¬ ((3 : Fin 4) < 1)) lt).elim
      · exact (Or.inl e)
    c7476 := if ha : pick false 2 = 0 then Or.inr (fun hb => (by decide : (0:Fin 4) ≠ 2) (ha.symm.trans hb)) else Or.inl ha
    c7478 := if ha : pick false 2 = 1 then Or.inr (fun hb => (by decide : (1:Fin 4) ≠ 2) (ha.symm.trans hb)) else Or.inl ha
    c7482 := by
      by_cases e : pick false 2 = 2
      · obtain ⟨t,lt,vt⟩ := h.previous false 2 1 (by rw [e]; decide)
        fin_cases t
        · exact (Or.inr (Or.inl (Fin.ext vt)))
        · exact (Or.inr (Or.inr (Fin.ext vt)))
        · exact ((by decide : ¬ ((2 : Fin 4) < 2)) lt).elim
        · exact ((by decide : ¬ ((3 : Fin 4) < 2)) lt).elim
      · exact (Or.inl e)
    c7483 := by
      by_cases e : pick false 2 = 3
      · obtain ⟨t,lt,vt⟩ := h.previous false 2 2 (by rw [e]; decide)
        fin_cases t
        · exact (Or.inr (Or.inl (Fin.ext vt)))
        · exact (Or.inr (Or.inr (Fin.ext vt)))
        · exact ((by decide : ¬ ((2 : Fin 4) < 2)) lt).elim
        · exact ((by decide : ¬ ((3 : Fin 4) < 2)) lt).elim
      · exact (Or.inl e)
    c7484 := if ha : pick false 3 = 0 then Or.inr (fun hb => (by decide : (0:Fin 4) ≠ 1) (ha.symm.trans hb)) else Or.inl ha
    c7487 := if ha : pick false 3 = 1 then Or.inr (fun hb => (by decide : (1:Fin 4) ≠ 2) (ha.symm.trans hb)) else Or.inl ha
    c7491 := by
      by_cases e : pick false 3 = 2
      · obtain ⟨t,lt,vt⟩ := h.previous false 3 1 (by rw [e]; decide)
        fin_cases t
        · exact (Or.inr (Or.inl (Fin.ext vt)))
        · exact (Or.inr (Or.inr (Or.inl (Fin.ext vt))))
        · exact (Or.inr (Or.inr (Or.inr (Fin.ext vt))))
        · exact ((by decide : ¬ ((3 : Fin 4) < 3)) lt).elim
      · exact (Or.inl e)
    c7492 := by
      by_cases e : pick false 3 = 3
      · obtain ⟨t,lt,vt⟩ := h.previous false 3 2 (by rw [e]; decide)
        fin_cases t
        · exact (Or.inr (Or.inl (Fin.ext vt)))
        · exact (Or.inr (Or.inr (Or.inl (Fin.ext vt))))
        · exact (Or.inr (Or.inr (Or.inr (Fin.ext vt))))
        · exact ((by decide : ¬ ((3 : Fin 4) < 3)) lt).elim
      · exact (Or.inl e)
    c7499 := by
      by_cases e : pick true 0 = 1
      · obtain ⟨t,lt,vt⟩ := h.previous true 0 0 (by rw [e]; decide)
        fin_cases t
        · exact ((by decide : ¬ ((0 : Fin 4) < 0)) lt).elim
        · exact ((by decide : ¬ ((1 : Fin 4) < 0)) lt).elim
        · exact ((by decide : ¬ ((2 : Fin 4) < 0)) lt).elim
        · exact ((by decide : ¬ ((3 : Fin 4) < 0)) lt).elim
      · exact e
    c7500 := by
      by_cases e : pick true 0 = 2
      · obtain ⟨t,lt,vt⟩ := h.previous true 0 1 (by rw [e]; decide)
        fin_cases t
        · exact ((by decide : ¬ ((0 : Fin 4) < 0)) lt).elim
        · exact ((by decide : ¬ ((1 : Fin 4) < 0)) lt).elim
        · exact ((by decide : ¬ ((2 : Fin 4) < 0)) lt).elim
        · exact ((by decide : ¬ ((3 : Fin 4) < 0)) lt).elim
      · exact e
    c7501 := by
      by_cases e : pick true 0 = 3
      · obtain ⟨t,lt,vt⟩ := h.previous true 0 2 (by rw [e]; decide)
        fin_cases t
        · exact ((by decide : ¬ ((0 : Fin 4) < 0)) lt).elim
        · exact ((by decide : ¬ ((1 : Fin 4) < 0)) lt).elim
        · exact ((by decide : ¬ ((2 : Fin 4) < 0)) lt).elim
        · exact ((by decide : ¬ ((3 : Fin 4) < 0)) lt).elim
      · exact e
    c7502 := if ha : pick true 1 = 0 then Or.inr (fun hb => (by decide : (0:Fin 4) ≠ 1) (ha.symm.trans hb)) else Or.inl ha
    c7509 := by
      by_cases e : pick true 1 = 2
      · obtain ⟨t,lt,vt⟩ := h.previous true 1 1 (by rw [e]; decide)
        fin_cases t
        · exact (Or.inr (Fin.ext vt))
        · exact ((by decide : ¬ ((1 : Fin 4) < 1)) lt).elim
        · exact ((by decide : ¬ ((2 : Fin 4) < 1)) lt).elim
        · exact ((by decide : ¬ ((3 : Fin 4) < 1)) lt).elim
      · exact (Or.inl e)
    c7510 := by
      by_cases e : pick true 1 = 3
      · obtain ⟨t,lt,vt⟩ := h.previous true 1 2 (by rw [e]; decide)
        fin_cases t
        · exact (Or.inr (Fin.ext vt))
        · exact ((by decide : ¬ ((1 : Fin 4) < 1)) lt).elim
        · exact ((by decide : ¬ ((2 : Fin 4) < 1)) lt).elim
        · exact ((by decide : ¬ ((3 : Fin 4) < 1)) lt).elim
      · exact (Or.inl e)
    c7511 := if ha : pick true 2 = 0 then Or.inr (fun hb => (by decide : (0:Fin 4) ≠ 1) (ha.symm.trans hb)) else Or.inl ha
    c7512 := if ha : pick true 2 = 0 then Or.inr (fun hb => (by decide : (0:Fin 4) ≠ 2) (ha.symm.trans hb)) else Or.inl ha
    c7514 := if ha : pick true 2 = 1 then Or.inr (fun hb => (by decide : (1:Fin 4) ≠ 2) (ha.symm.trans hb)) else Or.inl ha
    c7518 := by
      by_cases e : pick true 2 = 2
      · obtain ⟨t,lt,vt⟩ := h.previous true 2 1 (by rw [e]; decide)
        fin_cases t
        · exact (Or.inr (Or.inl (Fin.ext vt)))
        · exact (Or.inr (Or.inr (Fin.ext vt)))
        · exact ((by decide : ¬ ((2 : Fin 4) < 2)) lt).elim
        · exact ((by decide : ¬ ((3 : Fin 4) < 2)) lt).elim
      · exact (Or.inl e)
    c7519 := by
      by_cases e : pick true 2 = 3
      · obtain ⟨t,lt,vt⟩ := h.previous true 2 2 (by rw [e]; decide)
        fin_cases t
        · exact (Or.inr (Or.inl (Fin.ext vt)))
        · exact (Or.inr (Or.inr (Fin.ext vt)))
        · exact ((by decide : ¬ ((2 : Fin 4) < 2)) lt).elim
        · exact ((by decide : ¬ ((3 : Fin 4) < 2)) lt).elim
      · exact (Or.inl e)
    c7521 := if ha : pick true 3 = 0 then Or.inr (fun hb => (by decide : (0:Fin 4) ≠ 2) (ha.symm.trans hb)) else Or.inl ha
    c7523 := if ha : pick true 3 = 1 then Or.inr (fun hb => (by decide : (1:Fin 4) ≠ 2) (ha.symm.trans hb)) else Or.inl ha
    c7527 := by
      by_cases e : pick true 3 = 2
      · obtain ⟨t,lt,vt⟩ := h.previous true 3 1 (by rw [e]; decide)
        fin_cases t
        · exact (Or.inr (Or.inl (Fin.ext vt)))
        · exact (Or.inr (Or.inr (Or.inl (Fin.ext vt))))
        · exact (Or.inr (Or.inr (Or.inr (Fin.ext vt))))
        · exact ((by decide : ¬ ((3 : Fin 4) < 3)) lt).elim
      · exact (Or.inl e)
    c7528 := by
      by_cases e : pick true 3 = 3
      · obtain ⟨t,lt,vt⟩ := h.previous true 3 2 (by rw [e]; decide)
        fin_cases t
        · exact (Or.inr (Or.inl (Fin.ext vt)))
        · exact (Or.inr (Or.inr (Or.inl (Fin.ext vt))))
        · exact (Or.inr (Or.inr (Or.inr (Fin.ext vt))))
        · exact ((by decide : ¬ ((3 : Fin 4) < 3)) lt).elim
      · exact (Or.inl e)
  }
end Cached8101.EightSquare
