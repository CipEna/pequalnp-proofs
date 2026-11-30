import PEqualNP.Research.L_meta_8101.L_meta_8101_MT641Value
namespace Cached8101.MT641Trace
open CorePair
set_option linter.unusedVariables false
set_option maxRecDepth 8000
theorem rules66 {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨6,4,1⟩ : Shape)) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Input66 (value J) := by
  classical
  exact {
    c12410 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
    c12411 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c12412 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c12414 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c12418 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 9 (by decide) h1).symm)
    c12419 := cutNP (fun h0 h1 => h1 h0.1)
    c12420 := cutNN (fun h0 h1 => h0.2.1 h1)
    c12423 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c12424 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c12425 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c12426 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c12427 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c12430 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 9 (by decide) h1).symm)
    c12431 := cutNP (fun h0 h1 => h1 h0.1)
    c12432 := cutNN (fun h0 h1 => h0.2.1 h1)
    c12439 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c12443 := cutNP (fun h0 h1 => h1 h0.1)
    c12444 := cutNN (fun h0 h1 => h0.2.1 h1)
    c12452 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c12455 := cutNP (fun h0 h1 => h1 h0.1)
    c12456 := cutNN (fun h0 h1 => h0.2.1 h1)
    c12465 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 8 (by decide) h1).symm)
    c12467 := cutNP (fun h0 h1 => h1 h0.1)
    c12468 := cutNN (fun h0 h1 => h0.2.1 h1)
    c12478 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 9 (by decide) h1).symm)
    c12479 := cutPPPPPPPPP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 => (row J.toIndex ho pref true 6 3 (by decide) (by decide) (by decide)).elim (fun h => h0 h) (fun ex => none1 (P := fun r => omitAt J.toIndex true 6 3 r) ex h1 h2 h3 h4 h5 h6 h7 h8))
    c12484 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 4 4 (by decide) (by decide) h0 h1).symm)
    c12485 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 4 5 (by decide) (by decide) h0 h1).symm)
    c12486 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 4 6 (by decide) (by decide) h0 h1).symm)
    c12487 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 4 7 (by decide) (by decide) h0 h1).symm)
    c12488 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 4 8 (by decide) (by decide) h0 h1).symm)
    c12489 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 4 9 (by decide) (by decide) h0 h1).symm)
    c12490 := cutNP (fun h0 h1 => h1 h0.1)
    c12503 := cutNN (fun h0 h1 => h0.2.1 h1)
    c12514 := cutNP (fun h0 h1 => h1 h0.1)
    c12517 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
    c12518 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c12519 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c12520 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c12521 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c12523 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c12524 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 8 (by decide) h1).symm)
    c12525 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 9 (by decide) h1).symm)
    c12526 := cutNP (fun h0 h1 => h1 h0.1)
    c12529 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
    c12530 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c12531 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c12532 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c12534 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c12536 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 8 (by decide) h1).symm)
    c12538 := cutNP (fun h0 h1 => h1 h0.1)
    c12539 := cutNN (fun h0 h1 => h0.2.1 h1)
    c12546 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c12550 := cutNP (fun h0 h1 => h1 h0.1)
    c12551 := cutNN (fun h0 h1 => h0.2.1 h1)
    c12559 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c12562 := cutNP (fun h0 h1 => h1 h0.1)
    c12563 := cutNN (fun h0 h1 => h0.2.1 h1)
    c12572 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 8 (by decide) h1).symm)
    c12574 := cutNP (fun h0 h1 => h1 h0.1)
    c12575 := cutNN (fun h0 h1 => h0.2.1 h1)
    c12585 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 9 (by decide) h1).symm)
    c12586 := cutPPPPPPPPP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 => (row J.toIndex ho pref true 6 4 (by decide) (by decide) (by decide)).elim (fun h => h0 h) (fun ex => none1 (P := fun r => omitAt J.toIndex true 6 4 r) ex h1 h2 h3 h4 h5 h6 h7 h8))
    c12592 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 5 5 (by decide) (by decide) h0 h1).symm)
    c12593 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 5 6 (by decide) (by decide) h0 h1).symm)
    c12594 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 5 7 (by decide) (by decide) h0 h1).symm)
    c12595 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 5 8 (by decide) (by decide) h0 h1).symm)
    c12596 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 5 9 (by decide) (by decide) h0 h1).symm)
    c12597 := cutNP (fun h0 h1 => h1 h0.1)
    c12610 := cutNN (fun h0 h1 => h0.2.1 h1)
    c12621 := cutNP (fun h0 h1 => h1 h0.1)
    c12623 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 0 (by decide) h1).symm)
    c12626 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c12627 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c12628 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c12629 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c12630 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c12631 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 8 (by decide) h1).symm)
    c12632 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 9 (by decide) h1).symm)
    c12633 := cutNP (fun h0 h1 => h1 h0.1)
  }
theorem rules67 {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨6,4,1⟩ : Shape)) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Input67 (value J) := by
  classical
  exact {
    c12639 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c12640 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c12643 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 8 (by decide) h1).symm)
    c12644 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 9 (by decide) h1).symm)
    c12645 := cutNP (fun h0 h1 => h1 h0.1)
    c12646 := cutNN (fun h0 h1 => h0.2.1 h1)
    c12653 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c12657 := cutNP (fun h0 h1 => h1 h0.1)
    c12658 := cutNN (fun h0 h1 => h0.2.1 h1)
    c12666 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c12669 := cutNP (fun h0 h1 => h1 h0.1)
    c12670 := cutNN (fun h0 h1 => h0.2.1 h1)
    c12679 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 8 (by decide) h1).symm)
    c12681 := cutNP (fun h0 h1 => h1 h0.1)
    c12692 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 9 (by decide) h1).symm)
    c12693 := cutPPPPPPPPP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 => (row J.toIndex ho pref true 6 5 (by decide) (by decide) (by decide)).elim (fun h => h0 h) (fun ex => none1 (P := fun r => omitAt J.toIndex true 6 5 r) ex h1 h2 h3 h4 h5 h6 h7 h8))
    c12714 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 0 (by decide) h0 h1)
    c12715 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 1 (by decide) h0 h1)
    c12716 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 2 (by decide) h0 h1)
    c12717 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 3 (by decide) h0 h1)
    c12718 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 4 (by decide) h0 h1)
    c12719 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 5 (by decide) h0 h1)
    c12720 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 6 (by decide) h0 h1)
    c12721 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 7 (by decide) h0 h1)
    c12722 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 8 (by decide) h0 h1)
    c12723 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 9 (by decide) h0 h1)
    c12724 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 0 (by decide) h0 h1)
    c12725 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 1 (by decide) h0 h1)
    c12726 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 2 (by decide) h0 h1)
    c12727 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 3 (by decide) h0 h1)
    c12728 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 4 (by decide) h0 h1)
    c12729 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 5 (by decide) h0 h1)
    c12730 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 6 (by decide) h0 h1)
    c12731 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 7 (by decide) h0 h1)
    c12732 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 8 (by decide) h0 h1)
    c12733 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 9 (by decide) h0 h1)
    c12736 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 2 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c12738 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 3 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c12739 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 3 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c12741 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c12742 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c12743 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c12745 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c12746 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c12747 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c12748 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c12750 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 6 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 6 ≤ 1) l))
    c12751 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 6 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 6 ≤ 2) l))
    c12752 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 6 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 6 ≤ 3) l))
    c12753 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 6 from h2, show J.r true 1 = 4 from h3] at l
        exact (by decide : ¬ 6 ≤ 4) l))
    c12754 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 6 from h2, show J.r true 1 = 5 from h3] at l
        exact (by decide : ¬ 6 ≤ 5) l))
    c12756 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 7 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 7 ≤ 1) l))
    c12757 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 7 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 7 ≤ 2) l))
    c12758 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 7 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 7 ≤ 3) l))
    c12759 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 7 from h2, show J.r true 1 = 4 from h3] at l
        exact (by decide : ¬ 7 ≤ 4) l))
    c12760 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 7 from h2, show J.r true 1 = 5 from h3] at l
        exact (by decide : ¬ 7 ≤ 5) l))
    c12761 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 7 from h2, show J.r true 1 = 6 from h3] at l
        exact (by decide : ¬ 7 ≤ 6) l))
    c12791 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 2 from h0,show J.r false 1 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c12795 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 2 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c12797 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 3 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c12798 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 3 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c12800 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c12801 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c12802 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c12804 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c12806 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c12807 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c12809 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 6 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 6 ≤ 1) l))
    c12811 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 6 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 6 ≤ 3) l))
    c12812 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 6 from h2, show J.r true 1 = 4 from h3] at l
        exact (by decide : ¬ 6 ≤ 4) l))
    c12815 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 7 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 7 ≤ 1) l))
    c12817 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 7 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 7 ≤ 3) l))
    c12818 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 7 from h2, show J.r true 1 = 4 from h3] at l
        exact (by decide : ¬ 7 ≤ 4) l))
    c12819 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 7 from h2, show J.r true 1 = 5 from h3] at l
        exact (by decide : ¬ 7 ≤ 5) l))
    c12821 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 3 from h0,show J.r false 1 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c12823 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 3 from h0,show J.r false 1 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c12826 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 2 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c12831 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c12832 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c12835 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
  }
theorem rules68 {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨6,4,1⟩ : Shape)) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Input68 (value J) := by
  classical
  exact {
    c12836 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c12840 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 6 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 6 ≤ 1) l))
    c12841 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 6 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 6 ≤ 2) l))
    c12846 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 7 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 7 ≤ 1) l))
    c12847 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 7 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 7 ≤ 2) l))
    c12852 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 8 from h0,show J.r false 1 = 0 from h1] at l
        exact (by decide : ¬ 8 ≤ 0) l))
    c12854 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 8 from h0,show J.r false 1 = 2 from h1] at l
        exact (by decide : ¬ 8 ≤ 2) l))
    c12855 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 8 from h0,show J.r false 1 = 3 from h1] at l
        exact (by decide : ¬ 8 ≤ 3) l))
    c12886 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 2 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c12888 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 3 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c12891 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c12892 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c12893 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c12895 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c12896 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c12897 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c12898 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c12900 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 6 ≤ 1) l))
    c12901 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 6 ≤ 2) l))
    c12902 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 6 ≤ 3) l))
    c12903 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 4 from h3] at l
        exact (by decide : ¬ 6 ≤ 4) l))
    c12904 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 5 from h3] at l
        exact (by decide : ¬ 6 ≤ 5) l))
    c12906 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 7 ≤ 1) l))
    c12907 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 7 ≤ 2) l))
    c12908 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 7 ≤ 3) l))
    c12909 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 4 from h3] at l
        exact (by decide : ¬ 7 ≤ 4) l))
    c12910 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 5 from h3] at l
        exact (by decide : ¬ 7 ≤ 5) l))
    c12911 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 6 from h3] at l
        exact (by decide : ¬ 7 ≤ 6) l))
    c12941 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 2 from h0,show J.r false 2 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c12947 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 3 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c12950 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c12952 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c12954 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c12956 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c12957 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c12959 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 6 ≤ 1) l))
    c12961 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 6 ≤ 3) l))
    c12962 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 4 from h3] at l
        exact (by decide : ¬ 6 ≤ 4) l))
    c12963 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 5 from h3] at l
        exact (by decide : ¬ 6 ≤ 5) l))
    c12965 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 7 ≤ 1) l))
    c12967 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 7 ≤ 3) l))
    c12968 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 4 from h3] at l
        exact (by decide : ¬ 7 ≤ 4) l))
    c12969 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 5 from h3] at l
        exact (by decide : ¬ 7 ≤ 5) l))
    c12970 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 6 from h3] at l
        exact (by decide : ¬ 7 ≤ 6) l))
    c12971 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 3 from h0,show J.r false 2 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c12973 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 3 from h0,show J.r false 2 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c12981 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c12982 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c12985 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c12986 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c12988 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c12990 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 6 ≤ 1) l))
    c12991 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 6 ≤ 2) l))
    c12993 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 4 from h3] at l
        exact (by decide : ¬ 6 ≤ 4) l))
    c12994 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 5 from h3] at l
        exact (by decide : ¬ 6 ≤ 5) l))
    c12996 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 7 ≤ 1) l))
    c12997 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 7 ≤ 2) l))
    c12999 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 4 from h3] at l
        exact (by decide : ¬ 7 ≤ 4) l))
    c13000 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 5 from h3] at l
        exact (by decide : ¬ 7 ≤ 5) l))
    c13001 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 6 from h3] at l
        exact (by decide : ¬ 7 ≤ 6) l))
    c13002 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 8 from h0,show J.r false 2 = 0 from h1] at l
        exact (by decide : ¬ 8 ≤ 0) l))
    c13004 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 8 from h0,show J.r false 2 = 2 from h1] at l
        exact (by decide : ¬ 8 ≤ 2) l))
    c13005 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 8 from h0,show J.r false 2 = 3 from h1] at l
        exact (by decide : ¬ 8 ≤ 3) l))
    c13091 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 2 from h0,show J.r false 3 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c13095 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 2 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c13097 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 3 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c13098 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 3 from h2, show J.r true 3 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c13100 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c13101 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c13102 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c13104 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c13106 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c13107 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c13109 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 6 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 6 ≤ 1) l))
    c13111 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 6 from h2, show J.r true 3 = 3 from h3] at l
        exact (by decide : ¬ 6 ≤ 3) l))
    c13112 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 6 from h2, show J.r true 3 = 4 from h3] at l
        exact (by decide : ¬ 6 ≤ 4) l))
    c13113 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 6 from h2, show J.r true 3 = 5 from h3] at l
        exact (by decide : ¬ 6 ≤ 5) l))
    c13115 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 7 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 7 ≤ 1) l))
    c13117 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 7 from h2, show J.r true 3 = 3 from h3] at l
        exact (by decide : ¬ 7 ≤ 3) l))
    c13118 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 7 from h2, show J.r true 3 = 4 from h3] at l
        exact (by decide : ¬ 7 ≤ 4) l))
  }

end Cached8101.MT641Trace
