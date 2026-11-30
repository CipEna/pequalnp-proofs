import PEqualNP.Research.L_meta_8101.L_meta_8101_MT631Value
namespace Cached8101.MT631Trace
open CorePair
set_option linter.unusedVariables false
set_option maxRecDepth 8000
theorem rules54 {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨6,3,1⟩ : Shape)) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Input54 (value J) := by
  classical
  exact {
    c9619 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 1 7 (by decide) (by decide) h0 h1).symm)
    c9620 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 1 8 (by decide) (by decide) h0 h1).symm)
    c9621 := cutNP (fun h0 h1 => h1 h0.1)
    c9632 := cutNP (fun h0 h1 => h1 h0.1)
    c9633 := cutNN (fun h0 h1 => h0.2.1 h1)
    c9643 := cutNP (fun h0 h1 => h1 h0.1)
    c9644 := cutNN (fun h0 h1 => h0.2.1 h1)
    c9646 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
    c9647 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c9648 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c9649 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c9650 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c9651 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c9652 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c9653 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 8 (by decide) h1).symm)
    c9654 := cutNP (fun h0 h1 => h1 h0.1)
    c9657 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
    c9658 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c9659 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c9661 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c9662 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c9663 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c9664 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 8 (by decide) h1).symm)
    c9665 := cutNP (fun h0 h1 => h1 h0.1)
    c9666 := cutNN (fun h0 h1 => h0.2.1 h1)
    c9673 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c9676 := cutNP (fun h0 h1 => h1 h0.1)
    c9677 := cutNN (fun h0 h1 => h0.2.1 h1)
    c9685 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c9687 := cutNP (fun h0 h1 => h1 h0.1)
    c9688 := cutNN (fun h0 h1 => h0.2.1 h1)
    c9697 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 8 (by decide) h1).symm)
    c9698 := cutPPPPPPPP (fun h0 h1 h2 h3 h4 h5 h6 h7 => (row J.toIndex ho pref true 6 1 (by decide) (by decide) (by decide)).elim (fun h => h0 h) (fun ex => none1 (P := fun r => omitAt J.toIndex true 6 1 r) ex h1 h2 h3 h4 h5 h6 h7))
    c9703 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 2 4 (by decide) (by decide) h0 h1).symm)
    c9704 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 2 5 (by decide) (by decide) h0 h1).symm)
    c9705 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 2 6 (by decide) (by decide) h0 h1).symm)
    c9706 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 2 7 (by decide) (by decide) h0 h1).symm)
    c9707 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 2 8 (by decide) (by decide) h0 h1).symm)
    c9708 := cutNP (fun h0 h1 => h1 h0.1)
    c9719 := cutNP (fun h0 h1 => h1 h0.1)
    c9720 := cutNN (fun h0 h1 => h0.2.1 h1)
    c9730 := cutNP (fun h0 h1 => h1 h0.1)
    c9731 := cutNN (fun h0 h1 => h0.2.1 h1)
    c9732 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 0 (by decide) h1).symm)
    c9734 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c9735 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c9737 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c9738 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c9739 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c9740 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 8 (by decide) h1).symm)
    c9741 := cutNP (fun h0 h1 => h1 h0.1)
    c9742 := cutNN (fun h0 h1 => h0.2.1 h1)
    c9745 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c9746 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c9747 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c9748 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c9749 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c9750 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c9751 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 8 (by decide) h1).symm)
    c9752 := cutNP (fun h0 h1 => h1 h0.1)
    c9753 := cutNN (fun h0 h1 => h0.2.1 h1)
    c9760 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c9763 := cutNP (fun h0 h1 => h1 h0.1)
    c9764 := cutNN (fun h0 h1 => h0.2.1 h1)
    c9772 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c9774 := cutNP (fun h0 h1 => h1 h0.1)
    c9775 := cutNN (fun h0 h1 => h0.2.1 h1)
    c9784 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 8 (by decide) h1).symm)
    c9785 := cutPPPPPPPP (fun h0 h1 h2 h3 h4 h5 h6 h7 => (row J.toIndex ho pref true 6 2 (by decide) (by decide) (by decide)).elim (fun h => h0 h) (fun ex => none1 (P := fun r => omitAt J.toIndex true 6 2 r) ex h1 h2 h3 h4 h5 h6 h7))
    c9789 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 3 3 (by decide) (by decide) h0 h1).symm)
    c9790 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 3 4 (by decide) (by decide) h0 h1).symm)
    c9791 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 3 5 (by decide) (by decide) h0 h1).symm)
    c9792 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 3 6 (by decide) (by decide) h0 h1).symm)
    c9793 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 3 7 (by decide) (by decide) h0 h1).symm)
    c9794 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 3 8 (by decide) (by decide) h0 h1).symm)
    c9795 := cutNP (fun h0 h1 => h1 h0.1)
    c9807 := cutNN (fun h0 h1 => h0.2.1 h1)
    c9817 := cutNP (fun h0 h1 => h1 h0.1)
    c9819 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 0 (by decide) h1).symm)
    c9820 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
  }
theorem rules55 {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨6,3,1⟩ : Shape)) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Input55 (value J) := by
  classical
  exact {
    c9821 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c9822 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c9823 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c9824 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c9825 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c9826 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c9827 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 8 (by decide) h1).symm)
    c9828 := cutNP (fun h0 h1 => h1 h0.1)
    c9833 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c9834 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c9835 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c9836 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c9837 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c9839 := cutNP (fun h0 h1 => h1 h0.1)
    c9840 := cutNN (fun h0 h1 => h0.2.1 h1)
    c9847 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c9850 := cutNP (fun h0 h1 => h1 h0.1)
    c9851 := cutNN (fun h0 h1 => h0.2.1 h1)
    c9859 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c9861 := cutNP (fun h0 h1 => h1 h0.1)
    c9862 := cutNN (fun h0 h1 => h0.2.1 h1)
    c9871 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 8 (by decide) h1).symm)
    c9872 := cutPPPPPPPP (fun h0 h1 h2 h3 h4 h5 h6 h7 => (row J.toIndex ho pref true 6 3 (by decide) (by decide) (by decide)).elim (fun h => h0 h) (fun ex => none1 (P := fun r => omitAt J.toIndex true 6 3 r) ex h1 h2 h3 h4 h5 h6 h7))
    c9877 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 4 4 (by decide) (by decide) h0 h1).symm)
    c9878 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 4 5 (by decide) (by decide) h0 h1).symm)
    c9879 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 4 6 (by decide) (by decide) h0 h1).symm)
    c9880 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 4 7 (by decide) (by decide) h0 h1).symm)
    c9881 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 4 8 (by decide) (by decide) h0 h1).symm)
    c9882 := cutNP (fun h0 h1 => h1 h0.1)
    c9894 := cutNN (fun h0 h1 => h0.2.1 h1)
    c9904 := cutNP (fun h0 h1 => h1 h0.1)
    c9907 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
    c9908 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c9909 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c9910 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c9911 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c9912 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c9913 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c9914 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 8 (by decide) h1).symm)
    c9915 := cutNP (fun h0 h1 => h1 h0.1)
    c9921 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c9926 := cutNP (fun h0 h1 => h1 h0.1)
    c9927 := cutNN (fun h0 h1 => h0.2.1 h1)
    c9934 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c9937 := cutNP (fun h0 h1 => h1 h0.1)
    c9938 := cutNN (fun h0 h1 => h0.2.1 h1)
    c9946 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c9948 := cutNP (fun h0 h1 => h1 h0.1)
    c9949 := cutNN (fun h0 h1 => h0.2.1 h1)
    c9958 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 8 (by decide) h1).symm)
    c9959 := cutPPPPPPPP (fun h0 h1 h2 h3 h4 h5 h6 h7 => (row J.toIndex ho pref true 6 4 (by decide) (by decide) (by decide)).elim (fun h => h0 h) (fun ex => none1 (P := fun r => omitAt J.toIndex true 6 4 r) ex h1 h2 h3 h4 h5 h6 h7))
    c9965 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 5 5 (by decide) (by decide) h0 h1).symm)
    c9966 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 5 6 (by decide) (by decide) h0 h1).symm)
    c9967 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 5 7 (by decide) (by decide) h0 h1).symm)
    c9968 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 5 8 (by decide) (by decide) h0 h1).symm)
    c9969 := cutNP (fun h0 h1 => h1 h0.1)
    c9981 := cutNN (fun h0 h1 => h0.2.1 h1)
    c9991 := cutNP (fun h0 h1 => h1 h0.1)
    c9996 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c9998 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c10001 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 8 (by decide) h1).symm)
    c10002 := cutNP (fun h0 h1 => h1 h0.1)
    c10003 := cutNN (fun h0 h1 => h0.2.1 h1)
    c10005 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
    c10006 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c10009 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c10011 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c10012 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 8 (by decide) h1).symm)
    c10013 := cutNP (fun h0 h1 => h1 h0.1)
    c10014 := cutNN (fun h0 h1 => h0.2.1 h1)
    c10021 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c10024 := cutNP (fun h0 h1 => h1 h0.1)
    c10025 := cutNN (fun h0 h1 => h0.2.1 h1)
    c10033 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c10035 := cutNP (fun h0 h1 => h1 h0.1)
    c10036 := cutNN (fun h0 h1 => h0.2.1 h1)
    c10045 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 8 (by decide) h1).symm)
    c10046 := cutPPPPPPPP (fun h0 h1 h2 h3 h4 h5 h6 h7 => (row J.toIndex ho pref true 6 5 (by decide) (by decide) (by decide)).elim (fun h => h0 h) (fun ex => none1 (P := fun r => omitAt J.toIndex true 6 5 r) ex h1 h2 h3 h4 h5 h6 h7))
    c10065 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 0 (by decide) h0 h1)
    c10066 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 1 (by decide) h0 h1)
  }
theorem rules56 {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨6,3,1⟩ : Shape)) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Input56 (value J) := by
  classical
  exact {
    c10067 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 2 (by decide) h0 h1)
    c10068 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 3 (by decide) h0 h1)
    c10069 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 4 (by decide) h0 h1)
    c10070 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 5 (by decide) h0 h1)
    c10071 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 6 (by decide) h0 h1)
    c10072 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 7 (by decide) h0 h1)
    c10073 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 8 (by decide) h0 h1)
    c10074 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 0 (by decide) h0 h1)
    c10075 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 1 (by decide) h0 h1)
    c10076 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 2 (by decide) h0 h1)
    c10077 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 3 (by decide) h0 h1)
    c10078 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 4 (by decide) h0 h1)
    c10079 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 5 (by decide) h0 h1)
    c10080 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 6 (by decide) h0 h1)
    c10081 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 7 (by decide) h0 h1)
    c10082 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 8 (by decide) h0 h1)
    c10085 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 2 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c10087 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 3 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c10088 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 3 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c10090 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c10091 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c10092 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c10094 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c10095 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c10096 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c10097 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c10099 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 6 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 6 ≤ 1) l))
    c10100 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 6 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 6 ≤ 2) l))
    c10101 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 6 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 6 ≤ 3) l))
    c10102 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 6 from h2, show J.r true 1 = 4 from h3] at l
        exact (by decide : ¬ 6 ≤ 4) l))
    c10103 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 6 from h2, show J.r true 1 = 5 from h3] at l
        exact (by decide : ¬ 6 ≤ 5) l))
    c10126 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 2 from h0,show J.r false 1 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c10132 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 3 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c10135 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c10137 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c10139 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c10141 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c10144 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 6 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 6 ≤ 1) l))
    c10146 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 6 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 6 ≤ 3) l))
    c10148 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 6 from h2, show J.r true 1 = 5 from h3] at l
        exact (by decide : ¬ 6 ≤ 5) l))
    c10149 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 3 from h0,show J.r false 1 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c10151 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 3 from h0,show J.r false 1 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c10154 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 2 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c10159 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c10160 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c10163 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c10164 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c10168 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 6 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 6 ≤ 1) l))
    c10169 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 6 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 6 ≤ 2) l))
    c10173 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 7 from h0,show J.r false 1 = 0 from h1] at l
        exact (by decide : ¬ 7 ≤ 0) l))
    c10175 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 7 from h0,show J.r false 1 = 2 from h1] at l
        exact (by decide : ¬ 7 ≤ 2) l))
    c10176 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 7 from h0,show J.r false 1 = 3 from h1] at l
        exact (by decide : ¬ 7 ≤ 3) l))
    c10200 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 2 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c10202 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 3 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c10205 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c10206 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c10207 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c10209 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c10210 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c10211 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c10212 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c10214 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 6 ≤ 1) l))
    c10215 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 6 ≤ 2) l))
    c10216 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 6 ≤ 3) l))
    c10217 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 4 from h3] at l
        exact (by decide : ¬ 6 ≤ 4) l))
    c10218 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 5 from h3] at l
        exact (by decide : ¬ 6 ≤ 5) l))
    c10241 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 2 from h0,show J.r false 2 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c10247 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 3 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c10250 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c10252 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c10254 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c10256 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c10257 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c10259 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 6 ≤ 1) l))
    c10261 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 6 ≤ 3) l))
    c10262 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 4 from h3] at l
        exact (by decide : ¬ 6 ≤ 4) l))
    c10263 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 5 from h3] at l
        exact (by decide : ¬ 6 ≤ 5) l))
    c10264 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 3 from h0,show J.r false 2 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c10266 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 3 from h0,show J.r false 2 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c10269 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 2 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
  }

end Cached8101.MT631Trace
