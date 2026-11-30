import PEqualNP.Research.L_meta_8101.L_meta_8101_NO9Value
namespace Cached8101.NO9Trace
open Restricted Restricted.NineCuts
set_option maxRecDepth 8000
theorem rules96 {c} {m : NineWindow c} (I : NineIndex m) : Input96 (value I) := by
  classical
  exact {
    c10069 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 2 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 1) (e.trans h0))
           have hz := ((I.pair 3 2).mp h3).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 1) (e.trans h1))
           have le := spareSorted I 2 3 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (2 : Fin 5).val) le))
    c10071 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 2 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 1) (e.trans h0))
           have hz := ((I.pair 3 2).mp h3).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 1) (e.trans h1))
           have le := spareSorted I 2 3 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (2 : Fin 5).val) le))
    c10072 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 2 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 1) (e.trans h0))
           have hz := ((I.pair 3 3).mp h3).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 1) (e.trans h1))
           have le := spareSorted I 2 3 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (3 : Fin 5).val) le))
    c10073 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 5).val < (2 : Fin 5).val)) (by simpa only [show I.r 2 = 2 from h0,show I.r 3 = 0 from h1] using routeSorted I 2 3 (by decide) (by decide) (by decide)))
    c10074 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (1 : Fin 5).val < (2 : Fin 5).val)) (by simpa only [show I.r 2 = 2 from h0,show I.r 3 = 1 from h1] using routeSorted I 2 3 (by decide) (by decide) (by decide)))
    c10075 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 2 1).mp h2).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 2) (e.trans h0))
           have hz := ((I.pair 3 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 2) (e.trans h1))
           have le := spareSorted I 2 3 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (1 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10076 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 2 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 2) (e.trans h0))
           have hz := ((I.pair 3 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 2) (e.trans h1))
           have le := spareSorted I 2 3 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10077 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 2 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 2) (e.trans h0))
           have hz := ((I.pair 3 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 2) (e.trans h1))
           have le := spareSorted I 2 3 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (1 : Fin 5).val) le))
    c10078 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 2 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 2) (e.trans h0))
           have hz := ((I.pair 3 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 2) (e.trans h1))
           have le := spareSorted I 2 3 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10079 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 2 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 2) (e.trans h0))
           have hz := ((I.pair 3 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 2) (e.trans h1))
           have le := spareSorted I 2 3 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (1 : Fin 5).val) le))
    c10080 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 2 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 2) (e.trans h0))
           have hz := ((I.pair 3 3).mp h3).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 2) (e.trans h1))
           have le := spareSorted I 2 3 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (3 : Fin 5).val) le))
    c10081 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 5).val < (3 : Fin 5).val)) (by simpa only [show I.r 2 = 3 from h0,show I.r 3 = 0 from h1] using routeSorted I 2 3 (by decide) (by decide) (by decide)))
    c10082 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (1 : Fin 5).val < (3 : Fin 5).val)) (by simpa only [show I.r 2 = 3 from h0,show I.r 3 = 1 from h1] using routeSorted I 2 3 (by decide) (by decide) (by decide)))
    c10083 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (2 : Fin 5).val < (3 : Fin 5).val)) (by simpa only [show I.r 2 = 3 from h0,show I.r 3 = 2 from h1] using routeSorted I 2 3 (by decide) (by decide) (by decide)))
    c10084 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 2 1).mp h2).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 3) (e.trans h0))
           have hz := ((I.pair 3 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 3) (e.trans h1))
           have le := spareSorted I 2 3 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (1 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10085 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 2 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 3) (e.trans h0))
           have hz := ((I.pair 3 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 3) (e.trans h1))
           have le := spareSorted I 2 3 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10086 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 2 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 3) (e.trans h0))
           have hz := ((I.pair 3 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 3) (e.trans h1))
           have le := spareSorted I 2 3 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 5).val ≤ (1 : Fin 5).val) le))
    c10087 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 2 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 3) (e.trans h0))
           have hz := ((I.pair 3 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 3) (e.trans h1))
           have le := spareSorted I 2 3 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10088 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 2 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 3) (e.trans h0))
           have hz := ((I.pair 3 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 3) (e.trans h1))
           have le := spareSorted I 2 3 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (1 : Fin 5).val) le))
    c10089 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 2 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 3) (e.trans h0))
           have hz := ((I.pair 3 2).mp h3).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 3) (e.trans h1))
           have le := spareSorted I 2 3 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (2 : Fin 5).val) le))
    c10090 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 5).val < (4 : Fin 5).val)) (by simpa only [show I.r 2 = 4 from h0,show I.r 3 = 0 from h1] using routeSorted I 2 3 (by decide) (by decide) (by decide)))
    c10091 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (1 : Fin 5).val < (4 : Fin 5).val)) (by simpa only [show I.r 2 = 4 from h0,show I.r 3 = 1 from h1] using routeSorted I 2 3 (by decide) (by decide) (by decide)))
    c10092 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (2 : Fin 5).val < (4 : Fin 5).val)) (by simpa only [show I.r 2 = 4 from h0,show I.r 3 = 2 from h1] using routeSorted I 2 3 (by decide) (by decide) (by decide)))
    c10093 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (3 : Fin 5).val < (4 : Fin 5).val)) (by simpa only [show I.r 2 = 4 from h0,show I.r 3 = 3 from h1] using routeSorted I 2 3 (by decide) (by decide) (by decide)))
    c10094 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 2 1).mp h2).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 4) (e.trans h0))
           have hz := ((I.pair 3 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 4) (e.trans h1))
           have le := spareSorted I 2 3 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (1 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10095 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 2 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 4) (e.trans h0))
           have hz := ((I.pair 3 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 4) (e.trans h1))
           have le := spareSorted I 2 3 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10096 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 2 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 4) (e.trans h0))
           have hz := ((I.pair 3 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 4) (e.trans h1))
           have le := spareSorted I 2 3 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 5).val ≤ (1 : Fin 5).val) le))
    c10097 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 2 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 4) (e.trans h0))
           have hz := ((I.pair 3 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 4) (e.trans h1))
           have le := spareSorted I 2 3 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10098 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 2 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 4) (e.trans h0))
           have hz := ((I.pair 3 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 4) (e.trans h1))
           have le := spareSorted I 2 3 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (1 : Fin 5).val) le))
    c10099 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 2 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 4) (e.trans h0))
           have hz := ((I.pair 3 2).mp h3).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 4) (e.trans h1))
           have le := spareSorted I 2 3 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (2 : Fin 5).val) le))
    c10106 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 5).val < (1 : Fin 5).val)) (by simpa only [show I.r 3 = 1 from h0,show I.r 4 = 0 from h1] using routeSorted I 3 4 (by decide) (by decide) (by decide)))
    c10109 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 3 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 1) (e.trans h0))
           have hz := ((I.pair 4 2).mp h3).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 1) (e.trans h1))
           have le := spareSorted I 3 4 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (2 : Fin 5).val) le))
    c10110 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 3 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 1) (e.trans h0))
           have hz := ((I.pair 4 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 1) (e.trans h1))
           have le := spareSorted I 3 4 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10111 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 3 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 1) (e.trans h0))
           have hz := ((I.pair 4 2).mp h3).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 1) (e.trans h1))
           have le := spareSorted I 3 4 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (2 : Fin 5).val) le))
    c10112 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 3 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 1) (e.trans h0))
           have hz := ((I.pair 4 3).mp h3).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 1) (e.trans h1))
           have le := spareSorted I 3 4 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (3 : Fin 5).val) le))
    c10113 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 5).val < (2 : Fin 5).val)) (by simpa only [show I.r 3 = 2 from h0,show I.r 4 = 0 from h1] using routeSorted I 3 4 (by decide) (by decide) (by decide)))
    c10114 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (1 : Fin 5).val < (2 : Fin 5).val)) (by simpa only [show I.r 3 = 2 from h0,show I.r 4 = 1 from h1] using routeSorted I 3 4 (by decide) (by decide) (by decide)))
    c10115 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 3 1).mp h2).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 2) (e.trans h0))
           have hz := ((I.pair 4 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 2) (e.trans h1))
           have le := spareSorted I 3 4 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (1 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10116 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 3 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 2) (e.trans h0))
           have hz := ((I.pair 4 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 2) (e.trans h1))
           have le := spareSorted I 3 4 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10117 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 3 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 2) (e.trans h0))
           have hz := ((I.pair 4 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 2) (e.trans h1))
           have le := spareSorted I 3 4 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (1 : Fin 5).val) le))
    c10118 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 3 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 2) (e.trans h0))
           have hz := ((I.pair 4 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 2) (e.trans h1))
           have le := spareSorted I 3 4 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10119 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 3 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 2) (e.trans h0))
           have hz := ((I.pair 4 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 2) (e.trans h1))
           have le := spareSorted I 3 4 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (1 : Fin 5).val) le))
    c10120 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 3 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 2) (e.trans h0))
           have hz := ((I.pair 4 3).mp h3).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 2) (e.trans h1))
           have le := spareSorted I 3 4 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (3 : Fin 5).val) le))
    c10121 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 5).val < (3 : Fin 5).val)) (by simpa only [show I.r 3 = 3 from h0,show I.r 4 = 0 from h1] using routeSorted I 3 4 (by decide) (by decide) (by decide)))
    c10122 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (1 : Fin 5).val < (3 : Fin 5).val)) (by simpa only [show I.r 3 = 3 from h0,show I.r 4 = 1 from h1] using routeSorted I 3 4 (by decide) (by decide) (by decide)))
    c10123 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (2 : Fin 5).val < (3 : Fin 5).val)) (by simpa only [show I.r 3 = 3 from h0,show I.r 4 = 2 from h1] using routeSorted I 3 4 (by decide) (by decide) (by decide)))
    c10124 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 3 1).mp h2).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 3) (e.trans h0))
           have hz := ((I.pair 4 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 3) (e.trans h1))
           have le := spareSorted I 3 4 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (1 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10125 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 3 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 3) (e.trans h0))
           have hz := ((I.pair 4 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 3) (e.trans h1))
           have le := spareSorted I 3 4 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10126 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 3 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 3) (e.trans h0))
           have hz := ((I.pair 4 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 3) (e.trans h1))
           have le := spareSorted I 3 4 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 5).val ≤ (1 : Fin 5).val) le))
    c10127 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 3 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 3) (e.trans h0))
           have hz := ((I.pair 4 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 3) (e.trans h1))
           have le := spareSorted I 3 4 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10128 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 3 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 3) (e.trans h0))
           have hz := ((I.pair 4 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 3) (e.trans h1))
           have le := spareSorted I 3 4 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (1 : Fin 5).val) le))
    c10129 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 3 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 3) (e.trans h0))
           have hz := ((I.pair 4 2).mp h3).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 3) (e.trans h1))
           have le := spareSorted I 3 4 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (2 : Fin 5).val) le))
    c10130 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 5).val < (4 : Fin 5).val)) (by simpa only [show I.r 3 = 4 from h0,show I.r 4 = 0 from h1] using routeSorted I 3 4 (by decide) (by decide) (by decide)))
    c10131 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (1 : Fin 5).val < (4 : Fin 5).val)) (by simpa only [show I.r 3 = 4 from h0,show I.r 4 = 1 from h1] using routeSorted I 3 4 (by decide) (by decide) (by decide)))
    c10132 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (2 : Fin 5).val < (4 : Fin 5).val)) (by simpa only [show I.r 3 = 4 from h0,show I.r 4 = 2 from h1] using routeSorted I 3 4 (by decide) (by decide) (by decide)))
    c10133 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (3 : Fin 5).val < (4 : Fin 5).val)) (by simpa only [show I.r 3 = 4 from h0,show I.r 4 = 3 from h1] using routeSorted I 3 4 (by decide) (by decide) (by decide)))
    c10134 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 3 1).mp h2).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 4) (e.trans h0))
           have hz := ((I.pair 4 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 4) (e.trans h1))
           have le := spareSorted I 3 4 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (1 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10135 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 3 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 4) (e.trans h0))
           have hz := ((I.pair 4 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 4) (e.trans h1))
           have le := spareSorted I 3 4 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10136 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 3 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 4) (e.trans h0))
           have hz := ((I.pair 4 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 4) (e.trans h1))
           have le := spareSorted I 3 4 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 5).val ≤ (1 : Fin 5).val) le))
    c10137 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 3 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 4) (e.trans h0))
           have hz := ((I.pair 4 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 4) (e.trans h1))
           have le := spareSorted I 3 4 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10138 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 3 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 4) (e.trans h0))
           have hz := ((I.pair 4 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 4) (e.trans h1))
           have le := spareSorted I 3 4 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (1 : Fin 5).val) le))
    c10139 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 3 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 4) (e.trans h0))
           have hz := ((I.pair 4 2).mp h3).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 4) (e.trans h1))
           have le := spareSorted I 3 4 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (2 : Fin 5).val) le))
    c10140 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 0) (e.trans h0))
           have hz := ((I.pair 6 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 0) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 5).val ≤ (1 : Fin 5).val) le))
    c10141 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 0) (e.trans h0))
           have hz := ((I.pair 6 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 0) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (1 : Fin 5).val) le))
    c10142 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 0) (e.trans h0))
           have hz := ((I.pair 6 2).mp h3).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 0) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (2 : Fin 5).val) le))
    c10143 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 0) (e.trans h0))
           have hz := ((I.pair 6 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 0) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (1 : Fin 5).val) le))
    c10144 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 0) (e.trans h0))
           have hz := ((I.pair 6 2).mp h3).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 0) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (2 : Fin 5).val) le))
    c10145 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 0) (e.trans h0))
           have hz := ((I.pair 6 3).mp h3).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 0) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (3 : Fin 5).val) le))
    c10146 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 5).val < (1 : Fin 5).val)) (by simpa only [show I.r 5 = 1 from h0,show I.r 6 = 0 from h1] using routeSorted I 5 6 (by decide) (by decide) (by decide)))
    c10147 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 1) (e.trans h0))
           have hz := ((I.pair 6 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 1) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10148 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 1) (e.trans h0))
           have hz := ((I.pair 6 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 1) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10149 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 1) (e.trans h0))
           have hz := ((I.pair 6 2).mp h3).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 1) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (2 : Fin 5).val) le))
    c10150 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 1) (e.trans h0))
           have hz := ((I.pair 6 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 1) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10151 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 1) (e.trans h0))
           have hz := ((I.pair 6 2).mp h3).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 1) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (2 : Fin 5).val) le))
    c10152 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 1) (e.trans h0))
           have hz := ((I.pair 6 3).mp h3).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 1) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (3 : Fin 5).val) le))
    c10153 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 5).val < (2 : Fin 5).val)) (by simpa only [show I.r 5 = 2 from h0,show I.r 6 = 0 from h1] using routeSorted I 5 6 (by decide) (by decide) (by decide)))
    c10154 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (1 : Fin 5).val < (2 : Fin 5).val)) (by simpa only [show I.r 5 = 2 from h0,show I.r 6 = 1 from h1] using routeSorted I 5 6 (by decide) (by decide) (by decide)))
    c10155 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 1).mp h2).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 2) (e.trans h0))
           have hz := ((I.pair 6 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 2) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (1 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10156 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 2) (e.trans h0))
           have hz := ((I.pair 6 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 2) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10157 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 2) (e.trans h0))
           have hz := ((I.pair 6 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 2) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (1 : Fin 5).val) le))
  }
theorem rules97 {c} {m : NineWindow c} (I : NineIndex m) : Input97 (value I) := by
  classical
  exact {
    c10158 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 2) (e.trans h0))
           have hz := ((I.pair 6 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 2) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10159 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 2) (e.trans h0))
           have hz := ((I.pair 6 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 2) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (1 : Fin 5).val) le))
    c10160 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 2) (e.trans h0))
           have hz := ((I.pair 6 3).mp h3).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 2) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (3 : Fin 5).val) le))
    c10161 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 5).val < (3 : Fin 5).val)) (by simpa only [show I.r 5 = 3 from h0,show I.r 6 = 0 from h1] using routeSorted I 5 6 (by decide) (by decide) (by decide)))
    c10162 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (1 : Fin 5).val < (3 : Fin 5).val)) (by simpa only [show I.r 5 = 3 from h0,show I.r 6 = 1 from h1] using routeSorted I 5 6 (by decide) (by decide) (by decide)))
    c10163 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (2 : Fin 5).val < (3 : Fin 5).val)) (by simpa only [show I.r 5 = 3 from h0,show I.r 6 = 2 from h1] using routeSorted I 5 6 (by decide) (by decide) (by decide)))
    c10164 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 1).mp h2).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 3) (e.trans h0))
           have hz := ((I.pair 6 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 3) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (1 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10165 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 3) (e.trans h0))
           have hz := ((I.pair 6 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 3) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10166 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 3) (e.trans h0))
           have hz := ((I.pair 6 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 3) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 5).val ≤ (1 : Fin 5).val) le))
    c10167 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 3) (e.trans h0))
           have hz := ((I.pair 6 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 3) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10168 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 3) (e.trans h0))
           have hz := ((I.pair 6 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 3) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (1 : Fin 5).val) le))
    c10169 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 3) (e.trans h0))
           have hz := ((I.pair 6 2).mp h3).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 3) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (2 : Fin 5).val) le))
    c10170 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 5).val < (4 : Fin 5).val)) (by simpa only [show I.r 5 = 4 from h0,show I.r 6 = 0 from h1] using routeSorted I 5 6 (by decide) (by decide) (by decide)))
    c10171 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (1 : Fin 5).val < (4 : Fin 5).val)) (by simpa only [show I.r 5 = 4 from h0,show I.r 6 = 1 from h1] using routeSorted I 5 6 (by decide) (by decide) (by decide)))
    c10172 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (2 : Fin 5).val < (4 : Fin 5).val)) (by simpa only [show I.r 5 = 4 from h0,show I.r 6 = 2 from h1] using routeSorted I 5 6 (by decide) (by decide) (by decide)))
    c10173 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (3 : Fin 5).val < (4 : Fin 5).val)) (by simpa only [show I.r 5 = 4 from h0,show I.r 6 = 3 from h1] using routeSorted I 5 6 (by decide) (by decide) (by decide)))
    c10186 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 5).val < (1 : Fin 5).val)) (by simpa only [show I.r 6 = 1 from h0,show I.r 7 = 0 from h1] using routeSorted I 6 7 (by decide) (by decide) (by decide)))
    c10187 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 1) (e.trans h0))
           have hz := ((I.pair 7 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 1) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10188 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 1) (e.trans h0))
           have hz := ((I.pair 7 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 1) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10189 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 1) (e.trans h0))
           have hz := ((I.pair 7 2).mp h3).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 1) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (2 : Fin 5).val) le))
    c10190 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 1) (e.trans h0))
           have hz := ((I.pair 7 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 1) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10191 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 1) (e.trans h0))
           have hz := ((I.pair 7 2).mp h3).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 1) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (2 : Fin 5).val) le))
    c10192 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 1) (e.trans h0))
           have hz := ((I.pair 7 3).mp h3).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 1) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (3 : Fin 5).val) le))
    c10193 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 5).val < (2 : Fin 5).val)) (by simpa only [show I.r 6 = 2 from h0,show I.r 7 = 0 from h1] using routeSorted I 6 7 (by decide) (by decide) (by decide)))
    c10194 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (1 : Fin 5).val < (2 : Fin 5).val)) (by simpa only [show I.r 6 = 2 from h0,show I.r 7 = 1 from h1] using routeSorted I 6 7 (by decide) (by decide) (by decide)))
    c10195 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 1).mp h2).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 2) (e.trans h0))
           have hz := ((I.pair 7 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 2) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (1 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10196 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 2) (e.trans h0))
           have hz := ((I.pair 7 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 2) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10197 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 2) (e.trans h0))
           have hz := ((I.pair 7 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 2) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (1 : Fin 5).val) le))
    c10198 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 2) (e.trans h0))
           have hz := ((I.pair 7 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 2) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10199 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 2) (e.trans h0))
           have hz := ((I.pair 7 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 2) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (1 : Fin 5).val) le))
    c10200 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 2) (e.trans h0))
           have hz := ((I.pair 7 3).mp h3).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 2) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (3 : Fin 5).val) le))
    c10201 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 5).val < (3 : Fin 5).val)) (by simpa only [show I.r 6 = 3 from h0,show I.r 7 = 0 from h1] using routeSorted I 6 7 (by decide) (by decide) (by decide)))
    c10202 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (1 : Fin 5).val < (3 : Fin 5).val)) (by simpa only [show I.r 6 = 3 from h0,show I.r 7 = 1 from h1] using routeSorted I 6 7 (by decide) (by decide) (by decide)))
    c10203 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (2 : Fin 5).val < (3 : Fin 5).val)) (by simpa only [show I.r 6 = 3 from h0,show I.r 7 = 2 from h1] using routeSorted I 6 7 (by decide) (by decide) (by decide)))
    c10204 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 1).mp h2).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 3) (e.trans h0))
           have hz := ((I.pair 7 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 3) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (1 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10205 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 3) (e.trans h0))
           have hz := ((I.pair 7 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 3) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10206 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 3) (e.trans h0))
           have hz := ((I.pair 7 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 3) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 5).val ≤ (1 : Fin 5).val) le))
    c10207 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 3) (e.trans h0))
           have hz := ((I.pair 7 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 3) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10208 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 3) (e.trans h0))
           have hz := ((I.pair 7 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 3) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (1 : Fin 5).val) le))
    c10209 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 3) (e.trans h0))
           have hz := ((I.pair 7 2).mp h3).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 3) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (2 : Fin 5).val) le))
    c10210 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 5).val < (4 : Fin 5).val)) (by simpa only [show I.r 6 = 4 from h0,show I.r 7 = 0 from h1] using routeSorted I 6 7 (by decide) (by decide) (by decide)))
    c10211 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (1 : Fin 5).val < (4 : Fin 5).val)) (by simpa only [show I.r 6 = 4 from h0,show I.r 7 = 1 from h1] using routeSorted I 6 7 (by decide) (by decide) (by decide)))
    c10212 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (2 : Fin 5).val < (4 : Fin 5).val)) (by simpa only [show I.r 6 = 4 from h0,show I.r 7 = 2 from h1] using routeSorted I 6 7 (by decide) (by decide) (by decide)))
    c10213 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (3 : Fin 5).val < (4 : Fin 5).val)) (by simpa only [show I.r 6 = 4 from h0,show I.r 7 = 3 from h1] using routeSorted I 6 7 (by decide) (by decide) (by decide)))
    c10214 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 1).mp h2).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 4) (e.trans h0))
           have hz := ((I.pair 7 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 4) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (1 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10215 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 4) (e.trans h0))
           have hz := ((I.pair 7 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 4) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10216 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 4) (e.trans h0))
           have hz := ((I.pair 7 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 4) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 5).val ≤ (1 : Fin 5).val) le))
    c10217 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 4) (e.trans h0))
           have hz := ((I.pair 7 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 4) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10218 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 4) (e.trans h0))
           have hz := ((I.pair 7 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 4) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (1 : Fin 5).val) le))
    c10219 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 4) (e.trans h0))
           have hz := ((I.pair 7 2).mp h3).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 4) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (2 : Fin 5).val) le))
    c10226 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 5).val < (1 : Fin 5).val)) (by simpa only [show I.r 7 = 1 from h0,show I.r 8 = 0 from h1] using routeSorted I 7 8 (by decide) (by decide) (by decide)))
    c10227 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 7 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 1) (e.trans h0))
           have hz := ((I.pair 8 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 1) (e.trans h1))
           have le := spareSorted I 7 8 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10228 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 7 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 1) (e.trans h0))
           have hz := ((I.pair 8 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 1) (e.trans h1))
           have le := spareSorted I 7 8 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10229 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 7 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 1) (e.trans h0))
           have hz := ((I.pair 8 2).mp h3).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 1) (e.trans h1))
           have le := spareSorted I 7 8 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (2 : Fin 5).val) le))
    c10230 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 7 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 1) (e.trans h0))
           have hz := ((I.pair 8 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 1) (e.trans h1))
           have le := spareSorted I 7 8 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10231 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 7 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 1) (e.trans h0))
           have hz := ((I.pair 8 2).mp h3).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 1) (e.trans h1))
           have le := spareSorted I 7 8 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (2 : Fin 5).val) le))
    c10232 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 7 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 1) (e.trans h0))
           have hz := ((I.pair 8 3).mp h3).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 1) (e.trans h1))
           have le := spareSorted I 7 8 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (3 : Fin 5).val) le))
    c10233 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 5).val < (2 : Fin 5).val)) (by simpa only [show I.r 7 = 2 from h0,show I.r 8 = 0 from h1] using routeSorted I 7 8 (by decide) (by decide) (by decide)))
    c10234 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (1 : Fin 5).val < (2 : Fin 5).val)) (by simpa only [show I.r 7 = 2 from h0,show I.r 8 = 1 from h1] using routeSorted I 7 8 (by decide) (by decide) (by decide)))
    c10235 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 7 1).mp h2).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 2) (e.trans h0))
           have hz := ((I.pair 8 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 2) (e.trans h1))
           have le := spareSorted I 7 8 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (1 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10236 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 7 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 2) (e.trans h0))
           have hz := ((I.pair 8 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 2) (e.trans h1))
           have le := spareSorted I 7 8 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10237 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 7 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 2) (e.trans h0))
           have hz := ((I.pair 8 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 2) (e.trans h1))
           have le := spareSorted I 7 8 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (1 : Fin 5).val) le))
    c10238 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 7 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 2) (e.trans h0))
           have hz := ((I.pair 8 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 2) (e.trans h1))
           have le := spareSorted I 7 8 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10239 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 7 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 2) (e.trans h0))
           have hz := ((I.pair 8 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 2) (e.trans h1))
           have le := spareSorted I 7 8 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (1 : Fin 5).val) le))
    c10240 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 7 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 2) (e.trans h0))
           have hz := ((I.pair 8 3).mp h3).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 2) (e.trans h1))
           have le := spareSorted I 7 8 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (3 : Fin 5).val) le))
    c10241 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 5).val < (3 : Fin 5).val)) (by simpa only [show I.r 7 = 3 from h0,show I.r 8 = 0 from h1] using routeSorted I 7 8 (by decide) (by decide) (by decide)))
    c10242 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (1 : Fin 5).val < (3 : Fin 5).val)) (by simpa only [show I.r 7 = 3 from h0,show I.r 8 = 1 from h1] using routeSorted I 7 8 (by decide) (by decide) (by decide)))
    c10243 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (2 : Fin 5).val < (3 : Fin 5).val)) (by simpa only [show I.r 7 = 3 from h0,show I.r 8 = 2 from h1] using routeSorted I 7 8 (by decide) (by decide) (by decide)))
    c10244 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 7 1).mp h2).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 3) (e.trans h0))
           have hz := ((I.pair 8 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 3) (e.trans h1))
           have le := spareSorted I 7 8 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (1 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10245 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 7 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 3) (e.trans h0))
           have hz := ((I.pair 8 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 3) (e.trans h1))
           have le := spareSorted I 7 8 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10246 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 7 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 3) (e.trans h0))
           have hz := ((I.pair 8 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 3) (e.trans h1))
           have le := spareSorted I 7 8 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 5).val ≤ (1 : Fin 5).val) le))
    c10247 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 7 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 3) (e.trans h0))
           have hz := ((I.pair 8 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 3) (e.trans h1))
           have le := spareSorted I 7 8 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10248 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 7 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 3) (e.trans h0))
           have hz := ((I.pair 8 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 3) (e.trans h1))
           have le := spareSorted I 7 8 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (1 : Fin 5).val) le))
    c10249 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 7 4).mp h2).resolve_left (fun e => (by decide : (4 : Fin 5) ≠ 3) (e.trans h0))
           have hz := ((I.pair 8 2).mp h3).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 3) (e.trans h1))
           have le := spareSorted I 7 8 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (4 : Fin 5).val ≤ (2 : Fin 5).val) le))
    c10250 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 5).val < (4 : Fin 5).val)) (by simpa only [show I.r 7 = 4 from h0,show I.r 8 = 0 from h1] using routeSorted I 7 8 (by decide) (by decide) (by decide)))
    c10251 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (1 : Fin 5).val < (4 : Fin 5).val)) (by simpa only [show I.r 7 = 4 from h0,show I.r 8 = 1 from h1] using routeSorted I 7 8 (by decide) (by decide) (by decide)))
    c10252 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (2 : Fin 5).val < (4 : Fin 5).val)) (by simpa only [show I.r 7 = 4 from h0,show I.r 8 = 2 from h1] using routeSorted I 7 8 (by decide) (by decide) (by decide)))
    c10253 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (3 : Fin 5).val < (4 : Fin 5).val)) (by simpa only [show I.r 7 = 4 from h0,show I.r 8 = 3 from h1] using routeSorted I 7 8 (by decide) (by decide) (by decide)))
    c10254 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 7 1).mp h2).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 4) (e.trans h0))
           have hz := ((I.pair 8 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 4) (e.trans h1))
           have le := spareSorted I 7 8 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (1 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10255 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 7 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 4) (e.trans h0))
           have hz := ((I.pair 8 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 4) (e.trans h1))
           have le := spareSorted I 7 8 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 5).val ≤ (0 : Fin 5).val) le))
  }
theorem rules98 {c} {m : NineWindow c} (I : NineIndex m) : Input98 (value I) := by
  classical
  exact {
    c10256 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 7 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 4) (e.trans h0))
           have hz := ((I.pair 8 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 4) (e.trans h1))
           have le := spareSorted I 7 8 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 5).val ≤ (1 : Fin 5).val) le))
    c10257 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 7 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 4) (e.trans h0))
           have hz := ((I.pair 8 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 5) ≠ 4) (e.trans h1))
           have le := spareSorted I 7 8 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (0 : Fin 5).val) le))
    c10258 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 7 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 4) (e.trans h0))
           have hz := ((I.pair 8 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 5) ≠ 4) (e.trans h1))
           have le := spareSorted I 7 8 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (1 : Fin 5).val) le))
    c10259 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 7 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 5) ≠ 4) (e.trans h0))
           have hz := ((I.pair 8 2).mp h3).resolve_left (fun e => (by decide : (2 : Fin 5) ≠ 4) (e.trans h1))
           have le := spareSorted I 7 8 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 5).val ≤ (2 : Fin 5).val) le))
  }

end Cached8101.NO9Trace
