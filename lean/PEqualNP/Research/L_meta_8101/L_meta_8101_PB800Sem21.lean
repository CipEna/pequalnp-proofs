import PEqualNP.Research.L_meta_8101.L_meta_8101_PB800Value
namespace Cached8101.PB800Trace
open CorePair
set_option linter.unusedVariables false
set_option maxRecDepth 8000
theorem rules63 {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨8,0,0⟩ : Shape)) (count : (paired f).card=8) (all : ∀ d, SixCore.core K.A K.B d = tagged f d) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Input63 (value J) := by
  classical
  exact {
    c9214 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c9215 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c9217 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 5 from h0,show J.r false 4 = 0 from h1] at l
        exact (by decide : ¬ 5 ≤ 0) l))
    c9219 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 5 from h0,show J.r false 4 = 2 from h1] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c9220 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 5 from h0,show J.r false 4 = 3 from h1] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c9221 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 5 from h0,show J.r false 4 = 4 from h1] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c9268 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 2 from h0,show J.r false 5 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c9274 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 3 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c9275 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 3 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c9277 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 4 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c9278 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 4 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c9279 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 4 from h2, show J.r true 5 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c9281 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c9282 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c9283 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c9284 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c9285 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 3 from h0,show J.r false 5 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c9287 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 3 from h0,show J.r false 5 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c9290 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 2 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c9295 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 4 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c9296 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 4 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c9297 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 4 from h2, show J.r true 5 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c9299 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c9300 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c9302 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c9303 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 4 from h0,show J.r false 5 = 0 from h1] at l
        exact (by decide : ¬ 4 ≤ 0) l))
    c9305 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 4 from h0,show J.r false 5 = 2 from h1] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c9306 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 4 from h0,show J.r false 5 = 3 from h1] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c9309 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 2 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c9311 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 3 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c9312 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 3 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c9318 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c9319 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c9320 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c9321 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c9322 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 5 from h0,show J.r false 5 = 0 from h1] at l
        exact (by decide : ¬ 5 ≤ 0) l))
    c9324 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 5 from h0,show J.r false 5 = 2 from h1] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c9325 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 5 from h0,show J.r false 5 = 3 from h1] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c9326 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 5 from h0,show J.r false 5 = 4 from h1] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c9373 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 2 from h0,show J.r false 6 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c9390 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 3 from h0,show J.r false 6 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c9392 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 3 from h0,show J.r false 6 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c9395 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 2 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c9397 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 3 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c9398 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 3 from h2, show J.r true 6 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c9400 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 4 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c9401 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 4 from h2, show J.r true 6 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c9402 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 4 from h2, show J.r true 6 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c9404 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 5 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c9405 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 5 from h2, show J.r true 6 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c9408 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 4 from h0,show J.r false 6 = 0 from h1] at l
        exact (by decide : ¬ 4 ≤ 0) l))
    c9410 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 4 from h0,show J.r false 6 = 2 from h1] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c9411 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 4 from h0,show J.r false 6 = 3 from h1] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c9414 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 2 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c9416 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 3 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c9417 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 3 from h2, show J.r true 6 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c9423 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 5 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c9424 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 5 from h2, show J.r true 6 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c9425 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 5 from h2, show J.r true 6 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c9427 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 5 from h0,show J.r false 6 = 0 from h1] at l
        exact (by decide : ¬ 5 ≤ 0) l))
    c9429 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 5 from h0,show J.r false 6 = 2 from h1] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c9430 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 5 from h0,show J.r false 6 = 3 from h1] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c9431 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 5 from h0,show J.r false 6 = 4 from h1] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c9434 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 2 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c9436 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 3 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c9437 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 3 from h2, show J.r true 6 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c9439 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 4 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c9440 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 4 from h2, show J.r true 6 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c9441 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 4 from h2, show J.r true 6 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c9478 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 6 7 (by decide) (by decide) (by decide)).1
        rw [show J.r false 6 = 2 from h0,show J.r false 7 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c9495 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 6 7 (by decide) (by decide) (by decide)).1
        rw [show J.r false 6 = 3 from h0,show J.r false 7 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c9497 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 6 7 (by decide) (by decide) (by decide)).1
        rw [show J.r false 6 = 3 from h0,show J.r false 7 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c9500 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 6 7 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 6 = 2 from h2, show J.r true 7 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c9513 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 6 7 (by decide) (by decide) (by decide)).1
        rw [show J.r false 6 = 4 from h0,show J.r false 7 = 0 from h1] at l
        exact (by decide : ¬ 4 ≤ 0) l))
    c9515 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 6 7 (by decide) (by decide) (by decide)).1
        rw [show J.r false 6 = 4 from h0,show J.r false 7 = 2 from h1] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c9516 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 6 7 (by decide) (by decide) (by decide)).1
        rw [show J.r false 6 = 4 from h0,show J.r false 7 = 3 from h1] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c9519 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 6 7 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 6 = 2 from h2, show J.r true 7 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c9521 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 6 7 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 6 = 3 from h2, show J.r true 7 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c9522 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 6 7 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 6 = 3 from h2, show J.r true 7 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c9528 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 6 7 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 6 = 5 from h2, show J.r true 7 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
  }
theorem rules64 {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨8,0,0⟩ : Shape)) (count : (paired f).card=8) (all : ∀ d, SixCore.core K.A K.B d = tagged f d) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Input64 (value J) := by
  classical
  exact {
    c9529 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 6 7 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 6 = 5 from h2, show J.r true 7 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c9530 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 6 7 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 6 = 5 from h2, show J.r true 7 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c9532 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 6 7 (by decide) (by decide) (by decide)).1
        rw [show J.r false 6 = 5 from h0,show J.r false 7 = 0 from h1] at l
        exact (by decide : ¬ 5 ≤ 0) l))
    c9534 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 6 7 (by decide) (by decide) (by decide)).1
        rw [show J.r false 6 = 5 from h0,show J.r false 7 = 2 from h1] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c9535 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 6 7 (by decide) (by decide) (by decide)).1
        rw [show J.r false 6 = 5 from h0,show J.r false 7 = 3 from h1] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c9536 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 6 7 (by decide) (by decide) (by decide)).1
        rw [show J.r false 6 = 5 from h0,show J.r false 7 = 4 from h1] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c9539 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 6 7 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 6 = 2 from h2, show J.r true 7 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c9541 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 6 7 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 6 = 3 from h2, show J.r true 7 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c9542 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 6 7 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 6 = 3 from h2, show J.r true 7 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c9544 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 6 7 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 6 = 4 from h2, show J.r true 7 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c9545 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 6 7 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 6 = 4 from h2, show J.r true 7 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c9546 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 6 7 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 6 = 4 from h2, show J.r true 7 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c9557 := cutNN (fun h0 h1 => onlyOneExtraPure J.toIndex ho pref count all false 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) h0 h1)
    c9558 := cutNN (fun h0 h1 => onlyOneExtraPure J.toIndex ho pref count all false 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) h0 h1)
    c9559 := cutNN (fun h0 h1 => onlyOneExtraPure J.toIndex ho pref count all false 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) h0 h1)
    c9560 := cutNN (fun h0 h1 => onlyOneExtraPure J.toIndex ho pref count all false 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) h0 h1)
    c9561 := cutNN (fun h0 h1 => onlyOneExtraPure J.toIndex ho pref count all false 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) h0 h1)
    c9562 := cutNN (fun h0 h1 => onlyOneExtraPure J.toIndex ho pref count all false 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) h0 h1)
    c9568 := cutNN (fun h0 h1 => onlyOneExtraPure J.toIndex ho pref count all true 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) h0 h1)
    c9569 := cutNN (fun h0 h1 => onlyOneExtraPure J.toIndex ho pref count all true 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) h0 h1)
    c9570 := cutNN (fun h0 h1 => onlyOneExtraPure J.toIndex ho pref count all true 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) h0 h1)
    c9571 := cutNN (fun h0 h1 => onlyOneExtraPure J.toIndex ho pref count all true 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) h0 h1)
    c9572 := cutNN (fun h0 h1 => onlyOneExtraPure J.toIndex ho pref count all true 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) h0 h1)
    c9573 := cutNN (fun h0 h1 => onlyOneExtraPure J.toIndex ho pref count all true 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) h0 h1)
  }

end Cached8101.PB800Trace
