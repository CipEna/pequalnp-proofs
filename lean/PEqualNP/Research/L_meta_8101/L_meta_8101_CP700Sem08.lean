import PEqualNP.Research.L_meta_8101.L_meta_8101_CP700Value
namespace Cached8101.CP700Trace
open CorePair
set_option linter.unusedVariables false
set_option maxRecDepth 8000
theorem rules24 {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨7,0,0⟩ : Shape)) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Input24 (value J) := by
  classical
  exact {
    c5103 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 6 (by decide) h0 h1)
    c5105 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 1 (by decide) h0 h1)
    c5106 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 2 (by decide) h0 h1)
    c5107 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 3 (by decide) h0 h1)
    c5108 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 4 (by decide) h0 h1)
    c5109 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 5 (by decide) h0 h1)
    c5110 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 6 (by decide) h0 h1)
    c5111 := cutNN (fun h0 h1 => pureAbs J.toIndex true 4 0 (by decide) h0 h1)
    c5112 := cutNN (fun h0 h1 => pureAbs J.toIndex true 4 1 (by decide) h0 h1)
    c5113 := cutNN (fun h0 h1 => pureAbs J.toIndex true 4 2 (by decide) h0 h1)
    c5114 := cutNN (fun h0 h1 => pureAbs J.toIndex true 4 3 (by decide) h0 h1)
    c5115 := cutNN (fun h0 h1 => pureAbs J.toIndex true 4 4 (by decide) h0 h1)
    c5116 := cutNN (fun h0 h1 => pureAbs J.toIndex true 4 5 (by decide) h0 h1)
    c5117 := cutNN (fun h0 h1 => pureAbs J.toIndex true 4 6 (by decide) h0 h1)
    c5120 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 2 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c5122 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 3 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c5123 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 3 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c5125 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c5126 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c5139 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 2 from h0,show J.r false 1 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c5151 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 3 from h0,show J.r false 1 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c5153 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 3 from h0,show J.r false 1 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c5164 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 4 from h0,show J.r false 1 = 0 from h1] at l
        exact (by decide : ¬ 4 ≤ 0) l))
    c5166 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 4 from h0,show J.r false 1 = 2 from h1] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c5167 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 4 from h0,show J.r false 1 = 3 from h1] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c5180 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 2 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c5182 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 3 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c5183 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 3 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c5185 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c5187 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c5199 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 2 from h0,show J.r false 2 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c5211 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 3 from h0,show J.r false 2 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c5213 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 3 from h0,show J.r false 2 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c5224 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 4 from h0,show J.r false 2 = 0 from h1] at l
        exact (by decide : ¬ 4 ≤ 0) l))
    c5226 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 4 from h0,show J.r false 2 = 2 from h1] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c5227 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 4 from h0,show J.r false 2 = 3 from h1] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c5259 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 2 from h0,show J.r false 3 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c5263 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 2 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c5265 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 3 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c5268 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c5270 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c5271 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 3 from h0,show J.r false 3 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c5273 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 3 from h0,show J.r false 3 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c5276 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 2 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c5278 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 3 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c5281 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c5282 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c5284 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 4 from h0,show J.r false 3 = 0 from h1] at l
        exact (by decide : ¬ 4 ≤ 0) l))
    c5286 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 4 from h0,show J.r false 3 = 2 from h1] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c5287 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 4 from h0,show J.r false 3 = 3 from h1] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c5319 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 2 from h0,show J.r false 4 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c5325 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 3 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c5326 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 3 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c5328 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c5329 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c5330 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c5331 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 3 from h0,show J.r false 4 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c5333 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 3 from h0,show J.r false 4 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c5336 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 2 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c5341 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c5342 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c5344 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 4 from h0,show J.r false 4 = 0 from h1] at l
        exact (by decide : ¬ 4 ≤ 0) l))
    c5346 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 4 from h0,show J.r false 4 = 2 from h1] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c5347 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 4 from h0,show J.r false 4 = 3 from h1] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c5379 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 2 from h0,show J.r false 5 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c5388 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 4 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c5391 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 3 from h0,show J.r false 5 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c5393 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 3 from h0,show J.r false 5 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c5396 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 2 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c5401 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 4 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c5402 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 4 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c5404 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 4 from h0,show J.r false 5 = 0 from h1] at l
        exact (by decide : ¬ 4 ≤ 0) l))
    c5406 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 4 from h0,show J.r false 5 = 2 from h1] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c5407 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 4 from h0,show J.r false 5 = 3 from h1] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c5410 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 2 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c5412 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 3 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c5413 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 3 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c5415 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 4 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c5439 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 2 from h0,show J.r false 6 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c5451 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 3 from h0,show J.r false 6 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
  }
theorem rules25 {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨7,0,0⟩ : Shape)) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Input25 (value J) := by
  classical
  exact {
    c5453 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 3 from h0,show J.r false 6 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c5456 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 2 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c5461 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 4 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c5463 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 4 from h2, show J.r true 6 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c5464 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 4 from h0,show J.r false 6 = 0 from h1] at l
        exact (by decide : ¬ 4 ≤ 0) l))
    c5466 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 4 from h0,show J.r false 6 = 2 from h1] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c5467 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 4 from h0,show J.r false 6 = 3 from h1] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c5470 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 2 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c5472 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 3 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c5473 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 3 from h2, show J.r true 6 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c5476 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 4 from h2, show J.r true 6 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
  }

end Cached8101.CP700Trace
