import PEqualNP.Research.L_meta_8101.L_meta_8101_CP710Value
namespace Cached8101.CP710Trace
open CorePair
set_option linter.unusedVariables false
set_option maxRecDepth 8000
theorem rules42 {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨7,1,0⟩ : Shape)) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Input42 (value J) := by
  classical
  exact {
    c6525 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c6526 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c6527 := cutNP (fun h0 h1 => h1 h0.1)
    c6528 := cutNN (fun h0 h1 => h0.2.1 h1)
    c6534 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c6535 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c6536 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c6537 := cutNP (fun h0 h1 => h1 h0.1)
    c6538 := cutNN (fun h0 h1 => h0.2.1 h1)
    c6546 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c6547 := cutPPPPPPP (fun h0 h1 h2 h3 h4 h5 h6 => (row J.toIndex ho pref true 6 3 (by decide) (by decide) (by decide)).elim (fun h => h0 (tagOwn J.toIndex ho true 6 3 (by decide) h).symm) (fun ex => none1 (P := fun r => omitAt J.toIndex true 6 3 r) ex h1 h2 h3 h4 h5 h6))
    c6548 := cutNP (fun h0 h1 => h1 h0.1)
    c6558 := cutNP (fun h0 h1 => h1 h0.1)
    c6559 := cutNN (fun h0 h1 => h0.2.1 h1)
    c6568 := cutNP (fun h0 h1 => h1 h0.1)
    c6569 := cutNN (fun h0 h1 => h0.2.1 h1)
    c6571 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
    c6572 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c6573 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c6574 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c6576 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c6577 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c6578 := cutNP (fun h0 h1 => h1 h0.1)
    c6579 := cutNN (fun h0 h1 => h0.2.1 h1)
    c6584 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c6585 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c6586 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c6587 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c6588 := cutNP (fun h0 h1 => h1 h0.1)
    c6589 := cutNN (fun h0 h1 => h0.2.1 h1)
    c6594 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c6596 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c6597 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c6598 := cutNP (fun h0 h1 => h1 h0.1)
    c6599 := cutNN (fun h0 h1 => h0.2.1 h1)
    c6607 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c6608 := cutPPPPPPP (fun h0 h1 h2 h3 h4 h5 h6 => (row J.toIndex ho pref true 6 4 (by decide) (by decide) (by decide)).elim (fun h => h0 (tagOwn J.toIndex ho true 6 4 (by decide) h).symm) (fun ex => none1 (P := fun r => omitAt J.toIndex true 6 4 r) ex h1 h2 h3 h4 h5 h6))
    c6609 := cutNP (fun h0 h1 => h1 h0.1)
    c6619 := cutNP (fun h0 h1 => h1 h0.1)
    c6620 := cutNN (fun h0 h1 => h0.2.1 h1)
    c6629 := cutNP (fun h0 h1 => h1 h0.1)
    c6630 := cutNN (fun h0 h1 => h0.2.1 h1)
    c6632 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
    c6633 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c6634 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c6636 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c6637 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c6638 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c6639 := cutNP (fun h0 h1 => h1 h0.1)
    c6640 := cutNN (fun h0 h1 => h0.2.1 h1)
    c6646 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c6649 := cutNP (fun h0 h1 => h1 h0.1)
    c6650 := cutNN (fun h0 h1 => h0.2.1 h1)
    c6657 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c6659 := cutNP (fun h0 h1 => h1 h0.1)
    c6660 := cutNN (fun h0 h1 => h0.2.1 h1)
    c6668 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c6669 := cutPPPPPPP (fun h0 h1 h2 h3 h4 h5 h6 => (row J.toIndex ho pref true 6 5 (by decide) (by decide) (by decide)).elim (fun h => h0 (tagOwn J.toIndex ho true 6 5 (by decide) h).symm) (fun ex => none1 (P := fun r => omitAt J.toIndex true 6 5 r) ex h1 h2 h3 h4 h5 h6))
    c6686 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 0 (by decide) h0 h1)
    c6687 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 1 (by decide) h0 h1)
    c6688 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 2 (by decide) h0 h1)
    c6689 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 3 (by decide) h0 h1)
    c6690 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 4 (by decide) h0 h1)
    c6691 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 5 (by decide) h0 h1)
    c6692 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 6 (by decide) h0 h1)
    c6693 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 7 (by decide) h0 h1)
    c6694 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 0 (by decide) h0 h1)
    c6695 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 1 (by decide) h0 h1)
    c6696 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 2 (by decide) h0 h1)
    c6697 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 3 (by decide) h0 h1)
    c6698 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 4 (by decide) h0 h1)
    c6699 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 5 (by decide) h0 h1)
    c6700 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 6 (by decide) h0 h1)
    c6701 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 7 (by decide) h0 h1)
    c6703 := cutNN (fun h0 h1 => pureAbs J.toIndex true 4 1 (by decide) h0 h1)
    c6704 := cutNN (fun h0 h1 => pureAbs J.toIndex true 4 2 (by decide) h0 h1)
    c6705 := cutNN (fun h0 h1 => pureAbs J.toIndex true 4 3 (by decide) h0 h1)
    c6706 := cutNN (fun h0 h1 => pureAbs J.toIndex true 4 4 (by decide) h0 h1)
    c6707 := cutNN (fun h0 h1 => pureAbs J.toIndex true 4 5 (by decide) h0 h1)
    c6708 := cutNN (fun h0 h1 => pureAbs J.toIndex true 4 6 (by decide) h0 h1)
  }
theorem rules43 {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨7,1,0⟩ : Shape)) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Input43 (value J) := by
  classical
  exact {
    c6709 := cutNN (fun h0 h1 => pureAbs J.toIndex true 4 7 (by decide) h0 h1)
    c6712 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 2 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c6714 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 3 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c6715 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 3 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c6717 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c6718 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c6719 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c6721 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c6722 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c6723 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c6724 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c6741 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 2 from h0,show J.r false 1 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c6752 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c6756 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c6758 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 3 from h0,show J.r false 1 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c6760 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 3 from h0,show J.r false 1 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c6776 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 4 from h0,show J.r false 1 = 0 from h1] at l
        exact (by decide : ¬ 4 ≤ 0) l))
    c6778 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 4 from h0,show J.r false 1 = 2 from h1] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c6779 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 4 from h0,show J.r false 1 = 3 from h1] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c6797 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 2 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c6799 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 3 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c6800 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 3 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c6802 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c6803 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c6804 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c6806 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c6807 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c6808 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c6809 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c6826 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 2 from h0,show J.r false 2 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c6830 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 2 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c6832 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 3 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c6835 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c6837 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c6839 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c6841 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c6842 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c6843 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 3 from h0,show J.r false 2 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c6845 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 3 from h0,show J.r false 2 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c6848 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 2 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c6858 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c6861 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 4 from h0,show J.r false 2 = 0 from h1] at l
        exact (by decide : ¬ 4 ≤ 0) l))
    c6863 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 4 from h0,show J.r false 2 = 2 from h1] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c6864 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 4 from h0,show J.r false 2 = 3 from h1] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c6911 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 2 from h0,show J.r false 3 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c6917 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 3 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c6920 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c6922 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c6924 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c6926 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c6927 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c6928 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 3 from h0,show J.r false 3 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c6930 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 3 from h0,show J.r false 3 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c6933 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 2 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c6935 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 3 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c6938 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c6939 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c6942 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c6943 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c6945 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c6946 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 4 from h0,show J.r false 3 = 0 from h1] at l
        exact (by decide : ¬ 4 ≤ 0) l))
    c6948 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 4 from h0,show J.r false 3 = 2 from h1] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c6949 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 4 from h0,show J.r false 3 = 3 from h1] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c6996 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 2 from h0,show J.r false 4 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c7002 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 3 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c7003 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 3 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c7005 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c7006 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c7007 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c7009 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c7010 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c7011 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c7012 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c7013 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 3 from h0,show J.r false 4 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c7015 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 3 from h0,show J.r false 4 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c7018 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 2 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c7023 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c7024 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c7027 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c7028 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
  }
theorem rules44 {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨7,1,0⟩ : Shape)) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Input44 (value J) := by
  classical
  exact {
    c7030 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c7031 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 4 from h0,show J.r false 4 = 0 from h1] at l
        exact (by decide : ¬ 4 ≤ 0) l))
    c7033 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 4 from h0,show J.r false 4 = 2 from h1] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c7034 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 4 from h0,show J.r false 4 = 3 from h1] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c7081 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 2 from h0,show J.r false 5 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c7098 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 3 from h0,show J.r false 5 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c7100 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 3 from h0,show J.r false 5 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c7103 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 2 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c7105 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 3 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c7108 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 4 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c7109 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 4 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c7112 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c7113 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c7114 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c7115 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c7116 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 4 from h0,show J.r false 5 = 0 from h1] at l
        exact (by decide : ¬ 4 ≤ 0) l))
    c7118 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 4 from h0,show J.r false 5 = 2 from h1] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c7119 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 4 from h0,show J.r false 5 = 3 from h1] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c7122 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 2 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c7124 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 3 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c7125 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 3 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c7131 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c7132 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c7133 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c7166 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 2 from h0,show J.r false 6 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c7183 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 3 from h0,show J.r false 6 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c7185 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 3 from h0,show J.r false 6 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c7188 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 2 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c7190 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 3 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c7193 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 4 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c7194 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 4 from h2, show J.r true 6 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c7197 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 5 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c7198 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 5 from h2, show J.r true 6 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c7200 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 5 from h2, show J.r true 6 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c7201 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 4 from h0,show J.r false 6 = 0 from h1] at l
        exact (by decide : ¬ 4 ≤ 0) l))
    c7203 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 4 from h0,show J.r false 6 = 2 from h1] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c7204 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 4 from h0,show J.r false 6 = 3 from h1] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c7207 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 2 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c7209 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 3 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c7210 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 3 from h2, show J.r true 6 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c7212 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 4 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c7216 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 5 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c7217 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 5 from h2, show J.r true 6 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c7218 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 5 from h2, show J.r true 6 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
  }

end Cached8101.CP710Trace
