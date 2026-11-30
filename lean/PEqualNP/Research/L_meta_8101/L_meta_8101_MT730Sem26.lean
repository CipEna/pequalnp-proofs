import PEqualNP.Research.L_meta_8101.L_meta_8101_MT730Value
namespace Cached8101.MT730Trace
open CorePair
set_option linter.unusedVariables false
set_option maxRecDepth 8000
theorem rules78 {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨7,3,0⟩ : Shape)) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Input78 (value J) := by
  classical
  exact {
    c11731 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 7 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 7 ≤ 1) l))
    c11732 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 7 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 7 ≤ 2) l))
    c11733 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 7 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 7 ≤ 3) l))
    c11734 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 7 from h2, show J.r true 1 = 4 from h3] at l
        exact (by decide : ¬ 7 ≤ 4) l))
    c11735 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 7 from h2, show J.r true 1 = 5 from h3] at l
        exact (by decide : ¬ 7 ≤ 5) l))
    c11736 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 7 from h2, show J.r true 1 = 6 from h3] at l
        exact (by decide : ¬ 7 ≤ 6) l))
    c11766 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 2 from h0,show J.r false 1 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c11787 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 6 from h2, show J.r true 1 = 4 from h3] at l
        exact (by decide : ¬ 6 ≤ 4) l))
    c11788 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 6 from h2, show J.r true 1 = 5 from h3] at l
        exact (by decide : ¬ 6 ≤ 5) l))
    c11790 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 7 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 7 ≤ 1) l))
    c11793 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 7 from h2, show J.r true 1 = 4 from h3] at l
        exact (by decide : ¬ 7 ≤ 4) l))
    c11794 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 7 from h2, show J.r true 1 = 5 from h3] at l
        exact (by decide : ¬ 7 ≤ 5) l))
    c11795 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 7 from h2, show J.r true 1 = 6 from h3] at l
        exact (by decide : ¬ 7 ≤ 6) l))
    c11796 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 3 from h0,show J.r false 1 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c11798 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 3 from h0,show J.r false 1 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c11827 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 4 from h0,show J.r false 1 = 0 from h1] at l
        exact (by decide : ¬ 4 ≤ 0) l))
    c11829 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 4 from h0,show J.r false 1 = 2 from h1] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c11830 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 4 from h0,show J.r false 1 = 3 from h1] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c11861 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 2 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c11863 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 3 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c11866 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c11870 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c11871 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c11872 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c11873 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c11875 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 6 ≤ 1) l))
    c11876 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 6 ≤ 2) l))
    c11877 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 6 ≤ 3) l))
    c11878 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 4 from h3] at l
        exact (by decide : ¬ 6 ≤ 4) l))
    c11879 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 5 from h3] at l
        exact (by decide : ¬ 6 ≤ 5) l))
    c11881 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 7 ≤ 1) l))
    c11882 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 7 ≤ 2) l))
    c11883 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 7 ≤ 3) l))
    c11884 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 4 from h3] at l
        exact (by decide : ¬ 7 ≤ 4) l))
    c11885 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 5 from h3] at l
        exact (by decide : ¬ 7 ≤ 5) l))
    c11886 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 6 from h3] at l
        exact (by decide : ¬ 7 ≤ 6) l))
    c11916 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 2 from h0,show J.r false 2 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c11920 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 2 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c11922 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 3 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c11923 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 3 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c11925 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c11927 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c11929 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c11931 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c11932 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c11934 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 6 ≤ 1) l))
    c11936 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 6 ≤ 3) l))
    c11937 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 4 from h3] at l
        exact (by decide : ¬ 6 ≤ 4) l))
    c11938 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 5 from h3] at l
        exact (by decide : ¬ 6 ≤ 5) l))
    c11940 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 7 ≤ 1) l))
    c11941 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 7 ≤ 2) l))
    c11942 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 7 ≤ 3) l))
    c11943 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 4 from h3] at l
        exact (by decide : ¬ 7 ≤ 4) l))
    c11944 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 5 from h3] at l
        exact (by decide : ¬ 7 ≤ 5) l))
    c11945 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 6 from h3] at l
        exact (by decide : ¬ 7 ≤ 6) l))
    c11946 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 3 from h0,show J.r false 2 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c11948 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 3 from h0,show J.r false 2 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c11960 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c11961 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 5 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c11966 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 6 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 6 ≤ 2) l))
    c11971 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 7 ≤ 1) l))
    c11972 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 2 from h3] at l
        exact (by decide : ¬ 7 ≤ 2) l))
    c11974 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 4 from h3] at l
        exact (by decide : ¬ 7 ≤ 4) l))
    c11975 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 5 from h3] at l
        exact (by decide : ¬ 7 ≤ 5) l))
    c11976 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 7 from h2, show J.r true 2 = 6 from h3] at l
        exact (by decide : ¬ 7 ≤ 6) l))
    c11977 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 4 from h0,show J.r false 2 = 0 from h1] at l
        exact (by decide : ¬ 4 ≤ 0) l))
    c11979 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 4 from h0,show J.r false 2 = 2 from h1] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c11980 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 4 from h0,show J.r false 2 = 3 from h1] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c12066 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 2 from h0,show J.r false 3 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c12072 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 3 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c12073 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 3 from h2, show J.r true 3 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c12075 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c12076 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c12079 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c12080 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c12081 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c12082 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c12084 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 6 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 6 ≤ 1) l))
    c12085 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 6 from h2, show J.r true 3 = 2 from h3] at l
        exact (by decide : ¬ 6 ≤ 2) l))
    c12086 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 6 from h2, show J.r true 3 = 3 from h3] at l
        exact (by decide : ¬ 6 ≤ 3) l))
  }
theorem rules79 {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨7,3,0⟩ : Shape)) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Input79 (value J) := by
  classical
  exact {
    c12087 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 6 from h2, show J.r true 3 = 4 from h3] at l
        exact (by decide : ¬ 6 ≤ 4) l))
    c12088 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 6 from h2, show J.r true 3 = 5 from h3] at l
        exact (by decide : ¬ 6 ≤ 5) l))
    c12090 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 7 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 7 ≤ 1) l))
    c12091 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 7 from h2, show J.r true 3 = 2 from h3] at l
        exact (by decide : ¬ 7 ≤ 2) l))
    c12092 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 7 from h2, show J.r true 3 = 3 from h3] at l
        exact (by decide : ¬ 7 ≤ 3) l))
    c12093 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 7 from h2, show J.r true 3 = 4 from h3] at l
        exact (by decide : ¬ 7 ≤ 4) l))
    c12094 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 7 from h2, show J.r true 3 = 5 from h3] at l
        exact (by decide : ¬ 7 ≤ 5) l))
    c12095 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 7 from h2, show J.r true 3 = 6 from h3] at l
        exact (by decide : ¬ 7 ≤ 6) l))
    c12096 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 3 from h0,show J.r false 3 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c12098 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 3 from h0,show J.r false 3 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c12101 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 2 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c12106 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c12107 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c12108 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c12110 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c12111 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c12112 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c12113 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c12115 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 6 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 6 ≤ 1) l))
    c12116 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 6 from h2, show J.r true 3 = 2 from h3] at l
        exact (by decide : ¬ 6 ≤ 2) l))
    c12117 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 6 from h2, show J.r true 3 = 3 from h3] at l
        exact (by decide : ¬ 6 ≤ 3) l))
    c12118 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 6 from h2, show J.r true 3 = 4 from h3] at l
        exact (by decide : ¬ 6 ≤ 4) l))
    c12119 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 6 from h2, show J.r true 3 = 5 from h3] at l
        exact (by decide : ¬ 6 ≤ 5) l))
    c12121 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 7 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 7 ≤ 1) l))
    c12122 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 7 from h2, show J.r true 3 = 2 from h3] at l
        exact (by decide : ¬ 7 ≤ 2) l))
    c12123 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 7 from h2, show J.r true 3 = 3 from h3] at l
        exact (by decide : ¬ 7 ≤ 3) l))
    c12124 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 7 from h2, show J.r true 3 = 4 from h3] at l
        exact (by decide : ¬ 7 ≤ 4) l))
    c12125 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 7 from h2, show J.r true 3 = 5 from h3] at l
        exact (by decide : ¬ 7 ≤ 5) l))
    c12126 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 7 from h2, show J.r true 3 = 6 from h3] at l
        exact (by decide : ¬ 7 ≤ 6) l))
    c12127 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 4 from h0,show J.r false 3 = 0 from h1] at l
        exact (by decide : ¬ 4 ≤ 0) l))
    c12129 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 4 from h0,show J.r false 3 = 2 from h1] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c12130 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 4 from h0,show J.r false 3 = 3 from h1] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c12216 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 2 from h0,show J.r false 4 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c12222 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 3 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c12225 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c12229 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c12230 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c12231 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c12232 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c12234 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 6 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 6 ≤ 1) l))
    c12235 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 6 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 6 ≤ 2) l))
    c12236 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 6 from h2, show J.r true 4 = 3 from h3] at l
        exact (by decide : ¬ 6 ≤ 3) l))
    c12237 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 6 from h2, show J.r true 4 = 4 from h3] at l
        exact (by decide : ¬ 6 ≤ 4) l))
    c12238 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 6 from h2, show J.r true 4 = 5 from h3] at l
        exact (by decide : ¬ 6 ≤ 5) l))
    c12240 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 7 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 7 ≤ 1) l))
    c12242 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 7 from h2, show J.r true 4 = 3 from h3] at l
        exact (by decide : ¬ 7 ≤ 3) l))
    c12243 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 7 from h2, show J.r true 4 = 4 from h3] at l
        exact (by decide : ¬ 7 ≤ 4) l))
    c12244 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 7 from h2, show J.r true 4 = 5 from h3] at l
        exact (by decide : ¬ 7 ≤ 5) l))
    c12245 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 7 from h2, show J.r true 4 = 6 from h3] at l
        exact (by decide : ¬ 7 ≤ 6) l))
    c12246 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 3 from h0,show J.r false 4 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c12248 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 3 from h0,show J.r false 4 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c12251 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 2 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c12256 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c12257 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c12258 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c12260 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c12261 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c12262 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c12263 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c12265 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 6 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 6 ≤ 1) l))
    c12266 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 6 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 6 ≤ 2) l))
    c12267 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 6 from h2, show J.r true 4 = 3 from h3] at l
        exact (by decide : ¬ 6 ≤ 3) l))
    c12268 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 6 from h2, show J.r true 4 = 4 from h3] at l
        exact (by decide : ¬ 6 ≤ 4) l))
    c12269 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 6 from h2, show J.r true 4 = 5 from h3] at l
        exact (by decide : ¬ 6 ≤ 5) l))
    c12271 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 7 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 7 ≤ 1) l))
    c12272 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 7 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 7 ≤ 2) l))
    c12273 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 7 from h2, show J.r true 4 = 3 from h3] at l
        exact (by decide : ¬ 7 ≤ 3) l))
    c12274 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 7 from h2, show J.r true 4 = 4 from h3] at l
        exact (by decide : ¬ 7 ≤ 4) l))
    c12275 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 7 from h2, show J.r true 4 = 5 from h3] at l
        exact (by decide : ¬ 7 ≤ 5) l))
    c12276 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 7 from h2, show J.r true 4 = 6 from h3] at l
        exact (by decide : ¬ 7 ≤ 6) l))
    c12277 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 4 from h0,show J.r false 4 = 0 from h1] at l
        exact (by decide : ¬ 4 ≤ 0) l))
    c12279 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 4 from h0,show J.r false 4 = 2 from h1] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c12280 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 4 from h0,show J.r false 4 = 3 from h1] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c12366 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 2 from h0,show J.r false 5 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c12372 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 3 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c12375 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 4 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c12381 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c12386 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 6 from h2, show J.r true 5 = 3 from h3] at l
        exact (by decide : ¬ 6 ≤ 3) l))
    c12392 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 7 from h2, show J.r true 5 = 3 from h3] at l
        exact (by decide : ¬ 7 ≤ 3) l))
    c12396 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 3 from h0,show J.r false 5 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
  }
theorem rules80 {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨7,3,0⟩ : Shape)) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Input80 (value J) := by
  classical
  exact {
    c12398 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 3 from h0,show J.r false 5 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c12401 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 2 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c12406 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 4 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c12407 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 4 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c12410 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c12411 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c12413 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c12415 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 6 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 6 ≤ 1) l))
    c12416 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 6 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 6 ≤ 2) l))
    c12417 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 6 from h2, show J.r true 5 = 3 from h3] at l
        exact (by decide : ¬ 6 ≤ 3) l))
    c12418 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 6 from h2, show J.r true 5 = 4 from h3] at l
        exact (by decide : ¬ 6 ≤ 4) l))
    c12419 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 6 from h2, show J.r true 5 = 5 from h3] at l
        exact (by decide : ¬ 6 ≤ 5) l))
    c12421 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 7 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 7 ≤ 1) l))
    c12422 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 7 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 7 ≤ 2) l))
    c12424 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 7 from h2, show J.r true 5 = 4 from h3] at l
        exact (by decide : ¬ 7 ≤ 4) l))
    c12425 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 7 from h2, show J.r true 5 = 5 from h3] at l
        exact (by decide : ¬ 7 ≤ 5) l))
    c12426 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 7 from h2, show J.r true 5 = 6 from h3] at l
        exact (by decide : ¬ 7 ≤ 6) l))
    c12427 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 4 from h0,show J.r false 5 = 0 from h1] at l
        exact (by decide : ¬ 4 ≤ 0) l))
    c12429 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 4 from h0,show J.r false 5 = 2 from h1] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c12430 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 4 from h0,show J.r false 5 = 3 from h1] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c12433 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 2 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c12435 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 3 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c12436 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 3 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c12442 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c12443 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c12444 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c12447 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 6 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 6 ≤ 1) l))
    c12448 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 6 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 6 ≤ 2) l))
    c12449 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 6 from h2, show J.r true 5 = 3 from h3] at l
        exact (by decide : ¬ 6 ≤ 3) l))
    c12451 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 6 from h2, show J.r true 5 = 5 from h3] at l
        exact (by decide : ¬ 6 ≤ 5) l))
    c12453 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 7 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 7 ≤ 1) l))
    c12454 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 7 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 7 ≤ 2) l))
    c12455 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 7 from h2, show J.r true 5 = 3 from h3] at l
        exact (by decide : ¬ 7 ≤ 3) l))
    c12457 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 7 from h2, show J.r true 5 = 5 from h3] at l
        exact (by decide : ¬ 7 ≤ 5) l))
    c12458 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 7 from h2, show J.r true 5 = 6 from h3] at l
        exact (by decide : ¬ 7 ≤ 6) l))
    c12516 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 2 from h0,show J.r false 6 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c12546 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 3 from h0,show J.r false 6 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c12548 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 3 from h0,show J.r false 6 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c12551 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 2 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c12553 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 3 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c12554 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 3 from h2, show J.r true 6 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c12556 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 4 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c12557 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 4 from h2, show J.r true 6 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c12560 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 5 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c12561 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 5 from h2, show J.r true 6 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c12563 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 5 from h2, show J.r true 6 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c12565 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 6 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 6 ≤ 1) l))
    c12566 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 6 from h2, show J.r true 6 = 2 from h3] at l
        exact (by decide : ¬ 6 ≤ 2) l))
    c12568 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 6 from h2, show J.r true 6 = 4 from h3] at l
        exact (by decide : ¬ 6 ≤ 4) l))
    c12569 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 6 from h2, show J.r true 6 = 5 from h3] at l
        exact (by decide : ¬ 6 ≤ 5) l))
    c12571 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 7 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 7 ≤ 1) l))
    c12572 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 7 from h2, show J.r true 6 = 2 from h3] at l
        exact (by decide : ¬ 7 ≤ 2) l))
    c12574 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 7 from h2, show J.r true 6 = 4 from h3] at l
        exact (by decide : ¬ 7 ≤ 4) l))
    c12575 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 7 from h2, show J.r true 6 = 5 from h3] at l
        exact (by decide : ¬ 7 ≤ 5) l))
    c12576 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 7 from h2, show J.r true 6 = 6 from h3] at l
        exact (by decide : ¬ 7 ≤ 6) l))
    c12577 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 4 from h0,show J.r false 6 = 0 from h1] at l
        exact (by decide : ¬ 4 ≤ 0) l))
    c12579 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 4 from h0,show J.r false 6 = 2 from h1] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c12580 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 4 from h0,show J.r false 6 = 3 from h1] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c12583 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 2 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c12585 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 3 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c12586 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 3 from h2, show J.r true 6 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c12592 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 5 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c12593 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 5 from h2, show J.r true 6 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c12594 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 5 from h2, show J.r true 6 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c12597 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 6 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 6 ≤ 1) l))
    c12598 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 6 from h2, show J.r true 6 = 2 from h3] at l
        exact (by decide : ¬ 6 ≤ 2) l))
    c12599 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 6 from h2, show J.r true 6 = 3 from h3] at l
        exact (by decide : ¬ 6 ≤ 3) l))
    c12601 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 6 from h2, show J.r true 6 = 5 from h3] at l
        exact (by decide : ¬ 6 ≤ 5) l))
    c12603 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 7 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 7 ≤ 1) l))
    c12604 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 7 from h2, show J.r true 6 = 2 from h3] at l
        exact (by decide : ¬ 7 ≤ 2) l))
    c12605 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 7 from h2, show J.r true 6 = 3 from h3] at l
        exact (by decide : ¬ 7 ≤ 3) l))
    c12607 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 7 from h2, show J.r true 6 = 5 from h3] at l
        exact (by decide : ¬ 7 ≤ 5) l))
    c12608 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 7 from h2, show J.r true 6 = 6 from h3] at l
        exact (by decide : ¬ 7 ≤ 6) l))
  }

end Cached8101.MT730Trace
