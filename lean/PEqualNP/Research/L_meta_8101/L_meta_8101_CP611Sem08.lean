import PEqualNP.Research.L_meta_8101.L_meta_8101_CP611Value
namespace Cached8101.CP611Trace
open CorePair
set_option linter.unusedVariables false
set_option maxRecDepth 8000
theorem rules24 {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨6,1,1⟩ : Shape)) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Input24 (value J) := by
  classical
  exact {
    c5390 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 5 from h0,show J.r false 5 = 0 from h1] at l
        exact (by decide : ¬ 5 ≤ 0) l))
    c5392 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 5 from h0,show J.r false 5 = 2 from h1] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c5393 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 5 from h0,show J.r false 5 = 3 from h1] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c5396 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 2 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c5398 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 3 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c5399 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 3 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c5401 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 4 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c5402 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 4 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c5403 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 4 from h2, show J.r true 5 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
  }

end Cached8101.CP611Trace
