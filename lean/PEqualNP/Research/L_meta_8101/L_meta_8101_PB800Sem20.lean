import PEqualNP.Research.L_meta_8101.L_meta_8101_PB800Value
namespace Cached8101.PB800Trace
open CorePair
set_option linter.unusedVariables false
set_option maxRecDepth 8000
theorem rules60 {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨8,0,0⟩ : Shape)) (count : (paired f).card=8) (all : ∀ d, SixCore.core K.A K.B d = tagged f d) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Input60 (value J) := by
  classical
  exact {
    c8615 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c8616 := cutNP (fun h0 h1 => h1 h0.1)
    c8617 := cutNN (fun h0 h1 => h0.2.1 h1)
    c8619 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
    c8620 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c8621 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c8622 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c8623 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c8624 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c8625 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c8626 := cutNP (fun h0 h1 => h1 h0.1)
    c8627 := cutNN (fun h0 h1 => h0.2.1 h1)
    c8632 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c8633 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c8634 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c8635 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c8636 := cutNP (fun h0 h1 => h1 h0.1)
    c8637 := cutNN (fun h0 h1 => h0.2.1 h1)
    c8641 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c8642 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c8643 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c8644 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c8645 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c8646 := cutPPPPPPP (fun h0 h1 h2 h3 h4 h5 h6 => (row J.toIndex ho pref true 7 4 (by decide) (by decide) (by decide)).elim (fun h => h0 (tagOwn J.toIndex ho true 7 4 (by decide) h).symm) (fun ex => none1 (P := fun r => omitAt J.toIndex true 7 4 r) ex h1 h2 h3 h4 h5 h6))
    c8647 := cutNP (fun h0 h1 => h1 h0.1)
    c8657 := cutNP (fun h0 h1 => h1 h0.1)
    c8658 := cutNN (fun h0 h1 => h0.2.1 h1)
    c8667 := cutNP (fun h0 h1 => h1 h0.1)
    c8668 := cutNN (fun h0 h1 => h0.2.1 h1)
    c8669 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 0 (by decide) h1).symm)
    c8670 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
    c8671 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c8672 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c8673 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c8674 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c8675 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c8676 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c8677 := cutNP (fun h0 h1 => h1 h0.1)
    c8678 := cutNN (fun h0 h1 => h0.2.1 h1)
    c8680 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
    c8681 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c8682 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c8683 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c8684 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c8685 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c8686 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c8687 := cutNP (fun h0 h1 => h1 h0.1)
    c8688 := cutNN (fun h0 h1 => h0.2.1 h1)
    c8693 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c8694 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c8695 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c8696 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c8697 := cutNP (fun h0 h1 => h1 h0.1)
    c8698 := cutNN (fun h0 h1 => h0.2.1 h1)
    c8702 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c8705 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c8706 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c8707 := cutPPPPPPP (fun h0 h1 h2 h3 h4 h5 h6 => (row J.toIndex ho pref true 7 5 (by decide) (by decide) (by decide)).elim (fun h => h0 (tagOwn J.toIndex ho true 7 5 (by decide) h).symm) (fun ex => none1 (P := fun r => omitAt J.toIndex true 7 5 r) ex h1 h2 h3 h4 h5 h6))
    c8708 := cutNP (fun h0 h1 => h1 h0.1)
    c8719 := cutNN (fun h0 h1 => h0.2.1 h1)
    c8728 := cutNP (fun h0 h1 => h1 h0.1)
    c8729 := cutNN (fun h0 h1 => h0.2.1 h1)
    c8730 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 0 (by decide) h1).symm)
    c8731 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
    c8732 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c8733 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c8734 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c8737 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c8738 := cutNP (fun h0 h1 => h1 h0.1)
    c8739 := cutNN (fun h0 h1 => h0.2.1 h1)
    c8742 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c8743 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c8744 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c8746 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c8747 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c8748 := cutNP (fun h0 h1 => h1 h0.1)
    c8756 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c8757 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c8758 := cutNP (fun h0 h1 => h1 h0.1)
    c8759 := cutNN (fun h0 h1 => h0.2.1 h1)
  }
theorem rules61 {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨8,0,0⟩ : Shape)) (count : (paired f).card=8) (all : ∀ d, SixCore.core K.A K.B d = tagged f d) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Input61 (value J) := by
  classical
  exact {
    c8763 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c8767 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c8768 := cutPPPPPPP (fun h0 h1 h2 h3 h4 h5 h6 => (row J.toIndex ho pref true 7 6 (by decide) (by decide) (by decide)).elim (fun h => h0 (tagOwn J.toIndex ho true 7 6 (by decide) h).symm) (fun ex => none1 (P := fun r => omitAt J.toIndex true 7 6 r) ex h1 h2 h3 h4 h5 h6))
    c8785 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 0 (by decide) h0 h1)
    c8786 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 1 (by decide) h0 h1)
    c8787 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 2 (by decide) h0 h1)
    c8788 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 3 (by decide) h0 h1)
    c8789 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 4 (by decide) h0 h1)
    c8790 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 5 (by decide) h0 h1)
    c8791 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 6 (by decide) h0 h1)
    c8792 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 7 (by decide) h0 h1)
    c8793 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 0 (by decide) h0 h1)
    c8794 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 1 (by decide) h0 h1)
    c8795 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 2 (by decide) h0 h1)
    c8796 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 3 (by decide) h0 h1)
    c8797 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 4 (by decide) h0 h1)
    c8798 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 5 (by decide) h0 h1)
    c8799 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 6 (by decide) h0 h1)
    c8800 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 7 (by decide) h0 h1)
    c8801 := cutNN (fun h0 h1 => pureAbs J.toIndex true 4 0 (by decide) h0 h1)
    c8802 := cutNN (fun h0 h1 => pureAbs J.toIndex true 4 1 (by decide) h0 h1)
    c8803 := cutNN (fun h0 h1 => pureAbs J.toIndex true 4 2 (by decide) h0 h1)
    c8804 := cutNN (fun h0 h1 => pureAbs J.toIndex true 4 3 (by decide) h0 h1)
    c8805 := cutNN (fun h0 h1 => pureAbs J.toIndex true 4 4 (by decide) h0 h1)
    c8806 := cutNN (fun h0 h1 => pureAbs J.toIndex true 4 5 (by decide) h0 h1)
    c8807 := cutNN (fun h0 h1 => pureAbs J.toIndex true 4 6 (by decide) h0 h1)
    c8808 := cutNN (fun h0 h1 => pureAbs J.toIndex true 4 7 (by decide) h0 h1)
    c8809 := cutNN (fun h0 h1 => pureAbs J.toIndex true 5 0 (by decide) h0 h1)
    c8810 := cutNN (fun h0 h1 => pureAbs J.toIndex true 5 1 (by decide) h0 h1)
    c8811 := cutNN (fun h0 h1 => pureAbs J.toIndex true 5 2 (by decide) h0 h1)
    c8812 := cutNN (fun h0 h1 => pureAbs J.toIndex true 5 3 (by decide) h0 h1)
    c8813 := cutNN (fun h0 h1 => pureAbs J.toIndex true 5 4 (by decide) h0 h1)
    c8814 := cutNN (fun h0 h1 => pureAbs J.toIndex true 5 5 (by decide) h0 h1)
    c8815 := cutNN (fun h0 h1 => pureAbs J.toIndex true 5 6 (by decide) h0 h1)
    c8816 := cutNN (fun h0 h1 => pureAbs J.toIndex true 5 7 (by decide) h0 h1)
    c8819 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 2 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c8821 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 3 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c8822 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 3 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c8824 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c8825 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c8826 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c8828 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c8829 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c8830 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c8831 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c8848 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 2 from h0,show J.r false 1 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c8854 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 3 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c8855 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 3 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c8857 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c8859 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c8861 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c8863 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c8864 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c8865 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 3 from h0,show J.r false 1 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c8867 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 3 from h0,show J.r false 1 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c8870 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 2 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c8875 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c8876 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c8879 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c8880 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c8881 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c8882 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c8883 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 4 from h0,show J.r false 1 = 0 from h1] at l
        exact (by decide : ¬ 4 ≤ 0) l))
    c8885 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 4 from h0,show J.r false 1 = 2 from h1] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c8886 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 4 from h0,show J.r false 1 = 3 from h1] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c8902 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 5 from h0,show J.r false 1 = 0 from h1] at l
        exact (by decide : ¬ 5 ≤ 0) l))
    c8904 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 5 from h0,show J.r false 1 = 2 from h1] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c8905 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 5 from h0,show J.r false 1 = 3 from h1] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c8906 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 5 from h0,show J.r false 1 = 4 from h1] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c8926 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 3 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c8927 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 3 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c8929 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c8930 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c8931 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c8933 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c8934 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c8935 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c8953 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 2 from h0,show J.r false 2 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c8960 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 3 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c8962 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
  }
theorem rules62 {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨8,0,0⟩ : Shape)) (count : (paired f).card=8) (all : ∀ d, SixCore.core K.A K.B d = tagged f d) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Input62 (value J) := by
  classical
  exact {
    c8963 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c8964 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c8966 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c8967 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c8968 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c8969 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c8970 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 3 from h0,show J.r false 2 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c8972 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 3 from h0,show J.r false 2 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c8975 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 2 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c8980 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c8981 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c8982 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c8984 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c8985 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c8987 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c8988 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 4 from h0,show J.r false 2 = 0 from h1] at l
        exact (by decide : ¬ 4 ≤ 0) l))
    c8990 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 4 from h0,show J.r false 2 = 2 from h1] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c8991 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 4 from h0,show J.r false 2 = 3 from h1] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c9007 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 5 from h0,show J.r false 2 = 0 from h1] at l
        exact (by decide : ¬ 5 ≤ 0) l))
    c9009 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 5 from h0,show J.r false 2 = 2 from h1] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c9010 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 5 from h0,show J.r false 2 = 3 from h1] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c9011 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 5 from h0,show J.r false 2 = 4 from h1] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c9058 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 2 from h0,show J.r false 3 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c9064 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 3 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c9067 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c9068 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c9069 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c9071 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c9072 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c9073 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c9074 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c9075 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 3 from h0,show J.r false 3 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c9077 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 3 from h0,show J.r false 3 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c9085 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c9086 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c9089 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c9090 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c9091 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c9092 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c9093 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 4 from h0,show J.r false 3 = 0 from h1] at l
        exact (by decide : ¬ 4 ≤ 0) l))
    c9095 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 4 from h0,show J.r false 3 = 2 from h1] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c9096 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 4 from h0,show J.r false 3 = 3 from h1] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c9099 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 2 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c9101 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 3 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c9102 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 3 from h2, show J.r true 3 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c9108 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c9110 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c9112 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 5 from h0,show J.r false 3 = 0 from h1] at l
        exact (by decide : ¬ 5 ≤ 0) l))
    c9114 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 5 from h0,show J.r false 3 = 2 from h1] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c9115 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 5 from h0,show J.r false 3 = 3 from h1] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c9116 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 5 from h0,show J.r false 3 = 4 from h1] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c9163 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 2 from h0,show J.r false 4 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c9169 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 3 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c9170 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 3 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c9172 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c9173 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c9174 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c9176 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c9177 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c9178 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c9179 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c9180 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 3 from h0,show J.r false 4 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c9182 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 3 from h0,show J.r false 4 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c9185 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 2 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c9190 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c9191 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c9192 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c9194 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c9195 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c9197 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c9198 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 4 from h0,show J.r false 4 = 0 from h1] at l
        exact (by decide : ¬ 4 ≤ 0) l))
    c9200 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 4 from h0,show J.r false 4 = 2 from h1] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c9201 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 4 from h0,show J.r false 4 = 3 from h1] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c9204 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 2 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c9206 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 3 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c9207 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 3 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c9209 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c9210 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c9211 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c9213 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
  }

end Cached8101.PB800Trace
