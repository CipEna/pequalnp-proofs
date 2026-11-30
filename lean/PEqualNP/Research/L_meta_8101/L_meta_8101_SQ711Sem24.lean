import PEqualNP.Research.L_meta_8101.L_meta_8101_SQ711Value
namespace Cached8101.SQ711Trace
open CorePair
set_option linter.unusedVariables false
set_option maxRecDepth 8000
theorem rules72 {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨7,1,1⟩ : Shape)) (count : (paired f).card=7) (coresz : ∀ d, (SixCore.core K.A K.B d).card=8) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Input72 (value J) := by
  classical
  exact {
    c9941 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 3 from h0,show J.r false 3 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c9944 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 2 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c9946 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 3 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c9949 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c9950 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c9951 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c9953 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c9954 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c9955 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c9956 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c9957 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 4 from h0,show J.r false 3 = 0 from h1] at l
        exact (by decide : ¬ 4 ≤ 0) l))
    c9959 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 4 from h0,show J.r false 3 = 2 from h1] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c9960 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 4 from h0,show J.r false 3 = 3 from h1] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c9963 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 2 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c9965 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 3 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c9966 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 3 from h2, show J.r true 3 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c9968 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c9969 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c9970 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c9972 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c9973 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c9974 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c9975 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 5 from h2, show J.r true 3 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c9976 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 6 from h0,show J.r false 3 = 0 from h1] at l
        exact (by decide : ¬ 6 ≤ 0) l))
    c9978 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 6 from h0,show J.r false 3 = 2 from h1] at l
        exact (by decide : ¬ 6 ≤ 2) l))
    c9979 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 6 from h0,show J.r false 3 = 3 from h1] at l
        exact (by decide : ¬ 6 ≤ 3) l))
    c9980 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 6 from h0,show J.r false 3 = 4 from h1] at l
        exact (by decide : ¬ 6 ≤ 4) l))
    c10027 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 2 from h0,show J.r false 4 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c10033 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 3 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c10034 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 3 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c10036 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c10037 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c10038 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c10040 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c10041 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c10042 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c10043 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c10044 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 3 from h0,show J.r false 4 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c10046 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 3 from h0,show J.r false 4 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c10049 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 2 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c10051 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 3 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c10052 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 3 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c10054 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c10055 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c10056 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c10058 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c10059 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c10061 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c10062 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 4 from h0,show J.r false 4 = 0 from h1] at l
        exact (by decide : ¬ 4 ≤ 0) l))
    c10064 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 4 from h0,show J.r false 4 = 2 from h1] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c10065 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 4 from h0,show J.r false 4 = 3 from h1] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c10068 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 2 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c10070 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 3 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c10071 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 3 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c10073 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c10074 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c10075 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c10077 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c10078 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c10079 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 5 from h2, show J.r true 4 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c10081 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 6 from h0,show J.r false 4 = 0 from h1] at l
        exact (by decide : ¬ 6 ≤ 0) l))
    c10083 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 6 from h0,show J.r false 4 = 2 from h1] at l
        exact (by decide : ¬ 6 ≤ 2) l))
    c10084 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 6 from h0,show J.r false 4 = 3 from h1] at l
        exact (by decide : ¬ 6 ≤ 3) l))
    c10085 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 6 from h0,show J.r false 4 = 4 from h1] at l
        exact (by decide : ¬ 6 ≤ 4) l))
    c10132 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 2 from h0,show J.r false 5 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c10149 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 3 from h0,show J.r false 5 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c10151 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 3 from h0,show J.r false 5 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c10163 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c10166 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c10167 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 4 from h0,show J.r false 5 = 0 from h1] at l
        exact (by decide : ¬ 4 ≤ 0) l))
    c10169 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 4 from h0,show J.r false 5 = 2 from h1] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c10170 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 4 from h0,show J.r false 5 = 3 from h1] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c10173 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 2 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c10175 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 3 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c10176 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 3 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c10178 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 4 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c10182 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c10183 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c10184 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c10185 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
  }
theorem rules73 {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨7,1,1⟩ : Shape)) (count : (paired f).card=7) (coresz : ∀ d, (SixCore.core K.A K.B d).card=8) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Input73 (value J) := by
  classical
  exact {
    c10186 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 6 from h0,show J.r false 5 = 0 from h1] at l
        exact (by decide : ¬ 6 ≤ 0) l))
    c10188 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 6 from h0,show J.r false 5 = 2 from h1] at l
        exact (by decide : ¬ 6 ≤ 2) l))
    c10189 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 6 from h0,show J.r false 5 = 3 from h1] at l
        exact (by decide : ¬ 6 ≤ 3) l))
    c10190 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 6 from h0,show J.r false 5 = 4 from h1] at l
        exact (by decide : ¬ 6 ≤ 4) l))
    c10193 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 2 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c10195 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 3 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c10196 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 3 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c10198 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 4 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c10199 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 4 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c10200 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 4 from h2, show J.r true 5 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c10202 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c10203 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c10204 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c10205 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 5 from h2, show J.r true 5 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c10237 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 2 from h0,show J.r false 6 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c10254 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 3 from h0,show J.r false 6 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c10256 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 3 from h0,show J.r false 6 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c10272 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 4 from h0,show J.r false 6 = 0 from h1] at l
        exact (by decide : ¬ 4 ≤ 0) l))
    c10274 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 4 from h0,show J.r false 6 = 2 from h1] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c10275 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 4 from h0,show J.r false 6 = 3 from h1] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c10285 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 4 from h2, show J.r true 6 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c10289 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 5 from h2, show J.r true 6 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c10291 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 6 from h0,show J.r false 6 = 0 from h1] at l
        exact (by decide : ¬ 6 ≤ 0) l))
    c10293 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 6 from h0,show J.r false 6 = 2 from h1] at l
        exact (by decide : ¬ 6 ≤ 2) l))
    c10294 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 6 from h0,show J.r false 6 = 3 from h1] at l
        exact (by decide : ¬ 6 ≤ 3) l))
    c10295 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).1
        rw [show J.r false 5 = 6 from h0,show J.r false 6 = 4 from h1] at l
        exact (by decide : ¬ 6 ≤ 4) l))
    c10298 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 2 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c10300 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 3 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c10301 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 3 from h2, show J.r true 6 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c10303 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 4 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c10304 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 4 from h2, show J.r true 6 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c10305 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 4 from h2, show J.r true 6 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c10307 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 5 from h2, show J.r true 6 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c10308 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 5 from h2, show J.r true 6 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c10309 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 5 from h2, show J.r true 6 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c10310 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 5 6 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 5 = 5 from h2, show J.r true 6 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c10315 := cutNN (fun h0 h1 => onlyOneExtraSevenPure J.toIndex ho pref count coresz false 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) h0 h1)
    c10316 := cutNN (fun h0 h1 => onlyOneExtraSevenPure J.toIndex ho pref count coresz false 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) h0 h1)
    c10317 := cutNN (fun h0 h1 => onlyOneExtraSevenPure J.toIndex ho pref count coresz false 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) h0 h1)
    c10322 := cutNN (fun h0 h1 => onlyOneExtraSevenPure J.toIndex ho pref count coresz true 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) h0 h1)
    c10323 := cutNN (fun h0 h1 => onlyOneExtraSevenPure J.toIndex ho pref count coresz true 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) h0 h1)
    c10324 := cutNN (fun h0 h1 => onlyOneExtraSevenPure J.toIndex ho pref count coresz true 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) h0 h1)
  }

end Cached8101.SQ711Trace
