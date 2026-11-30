import PEqualNP.Research.L_meta_8101.L_meta_8101_P9JointScores
namespace Cached8101.ScoreTable
theorem prune {k p q : Nat} {L R : List S}
    (ok : joint k p q (L.filter (fun v => v.t==k)) (R.filter (fun w => w.t==k))=true) : joint k p q L R=true := by
  apply List.all_eq_true.mpr; intro v vm
  apply List.all_eq_true.mpr; intro w wm
  by_cases vt : v.t=k
  · by_cases wt : w.t=k
    · exact List.all_eq_true.mp (List.all_eq_true.mp ok v (List.mem_filter.mpr ⟨vm,by simp [vt]⟩)) w (List.mem_filter.mpr ⟨wm,by simp [wt]⟩)
    · simp [pairTest,wt]
  · simp [pairTest,vt]
end Cached8101.ScoreTable

