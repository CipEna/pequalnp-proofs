import PEqualNP.Research.L_meta_8101.L_meta_8101_MT631Value
namespace Cached8101.MT631Trace
open CorePair
set_option linter.unusedVariables false
set_option maxRecDepth 8000
theorem rules57 {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨6,3,1⟩ : Shape)) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Input57 (value J) := by
  classical
  exact {
    c10274 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c10275 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c10278 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c10279 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c10283 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 6 ≤ 1) l))
    c10284 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 6 ≤ 2) l))
    c10286 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 4 from h3] at l
        exact (by decide : ¬ 6 ≤ 4) l))
    c10287 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 5 from h3] at l
        exact (by decide : ¬ 6 ≤ 5) l))
    c10288 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 7 from h0,show J.r false 2 = 0 from h1] at l
        exact (by decide : ¬ 7 ≤ 0) l))
    c10290 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 7 from h0,show J.r false 2 = 2 from h1] at l
        exact (by decide : ¬ 7 ≤ 2) l))
    c10291 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 7 from h0,show J.r false 2 = 3 from h1] at l
        exact (by decide : ¬ 7 ≤ 3) l))
    c10356 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 2 from h0,show J.r false 3 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c10360 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 2 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c10362 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 3 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c10365 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c10367 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c10369 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c10371 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c10372 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c10374 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 6 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 6 ≤ 1) l))
    c10376 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 6 from h2, show J.r true 3 = 3 from h3] at l
        exact (by decide : ¬ 6 ≤ 3) l))
    c10377 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 6 from h2, show J.r true 3 = 4 from h3] at l
        exact (by decide : ¬ 6 ≤ 4) l))
    c10378 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 6 from h2, show J.r true 3 = 5 from h3] at l
        exact (by decide : ¬ 6 ≤ 5) l))
    c10379 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 3 from h0,show J.r false 3 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c10381 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 3 from h0,show J.r false 3 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c10384 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 2 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c10386 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 3 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c10389 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c10390 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c10391 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c10393 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c10394 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c10396 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c10398 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 6 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 6 ≤ 1) l))
    c10399 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 6 from h2, show J.r true 3 = 2 from h3] at l
        exact (by decide : ¬ 6 ≤ 2) l))
    c10401 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 6 from h2, show J.r true 3 = 4 from h3] at l
        exact (by decide : ¬ 6 ≤ 4) l))
    c10402 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 6 from h2, show J.r true 3 = 5 from h3] at l
        exact (by decide : ¬ 6 ≤ 5) l))
    c10403 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 7 from h0,show J.r false 3 = 0 from h1] at l
        exact (by decide : ¬ 7 ≤ 0) l))
    c10405 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 7 from h0,show J.r false 3 = 2 from h1] at l
        exact (by decide : ¬ 7 ≤ 2) l))
    c10406 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 7 from h0,show J.r false 3 = 3 from h1] at l
        exact (by decide : ¬ 7 ≤ 3) l))
    c10471 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 2 from h0,show J.r false 4 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c10480 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c10484 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c10486 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c10487 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c10489 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 6 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 6 ≤ 1) l))
    c10492 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 6 from h2, show J.r true 4 = 4 from h3] at l
        exact (by decide : ¬ 6 ≤ 4) l))
    c10493 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 6 from h2, show J.r true 4 = 5 from h3] at l
        exact (by decide : ¬ 6 ≤ 5) l))
    c10494 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 3 from h0,show J.r false 4 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c10496 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 3 from h0,show J.r false 4 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c10504 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c10505 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c10506 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c10508 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c10509 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c10510 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c10511 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c10513 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 6 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 6 ≤ 1) l))
    c10514 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 6 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 6 ≤ 2) l))
    c10515 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 6 from h2, show J.r true 4 = 3 from h3] at l
        exact (by decide : ¬ 6 ≤ 3) l))
    c10516 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 6 from h2, show J.r true 4 = 4 from h3] at l
        exact (by decide : ¬ 6 ≤ 4) l))
    c10517 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 6 from h2, show J.r true 4 = 5 from h3] at l
        exact (by decide : ¬ 6 ≤ 5) l))
    c10518 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 7 from h0,show J.r false 4 = 0 from h1] at l
        exact (by decide : ¬ 7 ≤ 0) l))
    c10520 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 7 from h0,show J.r false 4 = 2 from h1] at l
        exact (by decide : ¬ 7 ≤ 2) l))
    c10521 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 7 from h0,show J.r false 4 = 3 from h1] at l
        exact (by decide : ¬ 7 ≤ 3) l))
    c10524 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 2 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c10526 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 3 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c10527 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 3 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c10529 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c10530 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c10531 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c10533 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c10534 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c10535 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c10538 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 6 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 6 ≤ 1) l))
    c10539 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 6 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 6 ≤ 2) l))
    c10540 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 6 from h2, show J.r true 4 = 3 from h3] at l
        exact (by decide : ¬ 6 ≤ 3) l))
    c10586 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 2 from h0,show J.r false 5 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c10602 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c10606 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 6 from h2, show J.r true 5 = 3 from h3] at l
        exact (by decide : ¬ 6 ≤ 3) l))
  }
theorem rules58 {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨6,3,1⟩ : Shape)) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Input58 (value J) := by
  classical
  exact {
    c10607 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 6 from h2, show J.r true 5 = 4 from h3] at l
        exact (by decide : ¬ 6 ≤ 4) l))
    c10609 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 3 from h0,show J.r false 5 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c10611 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 3 from h0,show J.r false 5 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c10624 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c10626 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c10628 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 6 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 6 ≤ 1) l))
    c10629 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 6 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 6 ≤ 2) l))
    c10631 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 6 from h2, show J.r true 5 = 4 from h3] at l
        exact (by decide : ¬ 6 ≤ 4) l))
    c10632 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 6 from h2, show J.r true 5 = 5 from h3] at l
        exact (by decide : ¬ 6 ≤ 5) l))
    c10633 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 7 from h0,show J.r false 5 = 0 from h1] at l
        exact (by decide : ¬ 7 ≤ 0) l))
    c10635 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 7 from h0,show J.r false 5 = 2 from h1] at l
        exact (by decide : ¬ 7 ≤ 2) l))
    c10636 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 7 from h0,show J.r false 5 = 3 from h1] at l
        exact (by decide : ¬ 7 ≤ 3) l))
    c10639 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 2 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c10641 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 3 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c10642 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 3 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c10644 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 4 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c10645 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 4 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c10646 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 4 from h2, show J.r true 5 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c10648 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c10649 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c10650 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c10651 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c10653 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 6 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 6 ≤ 1) l))
    c10654 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 6 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 6 ≤ 2) l))
    c10655 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 6 from h2, show J.r true 5 = 3 from h3] at l
        exact (by decide : ¬ 6 ≤ 3) l))
    c10656 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 6 from h2, show J.r true 5 = 4 from h3] at l
        exact (by decide : ¬ 6 ≤ 4) l))
    c10657 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 6 from h2, show J.r true 5 = 5 from h3] at l
        exact (by decide : ¬ 6 ≤ 5) l))
  }

end Cached8101.MT631Trace
