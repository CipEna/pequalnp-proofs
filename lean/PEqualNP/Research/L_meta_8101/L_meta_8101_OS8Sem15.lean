import PEqualNP.Research.L_meta_8101.L_meta_8101_OS8Value
namespace Cached8101.OS8Trace
open Restricted Restricted.EightCuts
set_option maxRecDepth 8000
theorem rules45 {c} {m : EightWindow c} (I : EightIndex m) : Input45 (value I) := by
  classical
  exact {
    c5585 := cutNNP (fun h0 h1 h2 => h2 (Eq.mp (congrArg (fun z : V => I.x 2 ∈ near z) (show (m.target (I.x 5)) = (m.target (I.x 7)) from h0)) h1))
    c5586 := cutNPN (fun h0 h1 h2 => h1 (Eq.mpr (congrArg (fun z : V => I.x 2 ∈ near z) (show (m.target (I.x 5)) = (m.target (I.x 7)) from h0)) h2))
    c5587 := cutNNP (fun h0 h1 h2 => h2 (Eq.mp (congrArg (fun z : V => I.x 3 ∈ near z) (show (m.target (I.x 5)) = (m.target (I.x 7)) from h0)) h1))
    c5588 := cutNPN (fun h0 h1 h2 => h1 (Eq.mpr (congrArg (fun z : V => I.x 3 ∈ near z) (show (m.target (I.x 5)) = (m.target (I.x 7)) from h0)) h2))
    c5589 := cutNNP (fun h0 h1 h2 => h2 (Eq.mp (congrArg (fun z : V => I.x 4 ∈ near z) (show (m.target (I.x 5)) = (m.target (I.x 7)) from h0)) h1))
    c5590 := cutNPN (fun h0 h1 h2 => h1 (Eq.mpr (congrArg (fun z : V => I.x 4 ∈ near z) (show (m.target (I.x 5)) = (m.target (I.x 7)) from h0)) h2))
    c5591 := cutNNP (fun h0 h1 h2 => h2 (Eq.mp (congrArg (fun z : V => I.x 5 ∈ near z) (show (m.target (I.x 5)) = (m.target (I.x 7)) from h0)) h1))
    c5592 := cutNPN (fun h0 h1 h2 => h1 (Eq.mpr (congrArg (fun z : V => I.x 5 ∈ near z) (show (m.target (I.x 5)) = (m.target (I.x 7)) from h0)) h2))
    c5593 := cutNNP (fun h0 h1 h2 => h2 (Eq.mp (congrArg (fun z : V => I.x 6 ∈ near z) (show (m.target (I.x 5)) = (m.target (I.x 7)) from h0)) h1))
    c5594 := cutNPN (fun h0 h1 h2 => h1 (Eq.mpr (congrArg (fun z : V => I.x 6 ∈ near z) (show (m.target (I.x 5)) = (m.target (I.x 7)) from h0)) h2))
    c5595 := cutNNP (fun h0 h1 h2 => h2 (Eq.mp (congrArg (fun z : V => I.x 7 ∈ near z) (show (m.target (I.x 5)) = (m.target (I.x 7)) from h0)) h1))
    c5596 := cutNPN (fun h0 h1 h2 => h1 (Eq.mpr (congrArg (fun z : V => I.x 7 ∈ near z) (show (m.target (I.x 5)) = (m.target (I.x 7)) from h0)) h2))
    c5597 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 0 1 (by decide) h0 h1 h2 h3 h4)
    c5598 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 0 2 (by decide) h0 h1 h2 h3 h4)
    c5599 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 0 3 (by decide) h0 h1 h2 h3 h4)
    c5600 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 0 4 (by decide) h0 h1 h2 h3 h4)
    c5601 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 0 5 (by decide) h0 h1 h2 h3 h4)
    c5602 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 0 6 (by decide) h0 h1 h2 h3 h4)
    c5605 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 1 3 (by decide) h0 h1 h2 h3 h4)
    c5606 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 1 4 (by decide) h0 h1 h2 h3 h4)
    c5607 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 1 5 (by decide) h0 h1 h2 h3 h4)
    c5608 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 1 6 (by decide) h0 h1 h2 h3 h4)
    c5610 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 2 3 (by decide) h0 h1 h2 h3 h4)
    c5611 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 2 4 (by decide) h0 h1 h2 h3 h4)
    c5613 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 2 6 (by decide) h0 h1 h2 h3 h4)
    c5615 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 3 4 (by decide) h0 h1 h2 h3 h4)
    c5616 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 3 5 (by decide) h0 h1 h2 h3 h4)
    c5617 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 3 6 (by decide) h0 h1 h2 h3 h4)
    c5618 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 3 7 (by decide) h0 h1 h2 h3 h4)
    c5619 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 4 5 (by decide) h0 h1 h2 h3 h4)
    c5620 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 4 6 (by decide) h0 h1 h2 h3 h4)
    c5622 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 5 6 (by decide) h0 h1 h2 h3 h4)
    c5624 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 6 7 (by decide) h0 h1 h2 h3 h4)
    c5625 := cutNNP (fun h0 h1 h2 => h2 (Eq.mp (congrArg (fun z : V => I.x 0 ∈ near z) (show (m.target (I.x 6)) = (m.target (I.x 7)) from h0)) h1))
    c5626 := cutNPN (fun h0 h1 h2 => h1 (Eq.mpr (congrArg (fun z : V => I.x 0 ∈ near z) (show (m.target (I.x 6)) = (m.target (I.x 7)) from h0)) h2))
    c5627 := cutNNP (fun h0 h1 h2 => h2 (Eq.mp (congrArg (fun z : V => I.x 1 ∈ near z) (show (m.target (I.x 6)) = (m.target (I.x 7)) from h0)) h1))
    c5628 := cutNPN (fun h0 h1 h2 => h1 (Eq.mpr (congrArg (fun z : V => I.x 1 ∈ near z) (show (m.target (I.x 6)) = (m.target (I.x 7)) from h0)) h2))
    c5629 := cutNNP (fun h0 h1 h2 => h2 (Eq.mp (congrArg (fun z : V => I.x 2 ∈ near z) (show (m.target (I.x 6)) = (m.target (I.x 7)) from h0)) h1))
    c5630 := cutNPN (fun h0 h1 h2 => h1 (Eq.mpr (congrArg (fun z : V => I.x 2 ∈ near z) (show (m.target (I.x 6)) = (m.target (I.x 7)) from h0)) h2))
    c5631 := cutNNP (fun h0 h1 h2 => h2 (Eq.mp (congrArg (fun z : V => I.x 3 ∈ near z) (show (m.target (I.x 6)) = (m.target (I.x 7)) from h0)) h1))
    c5632 := cutNPN (fun h0 h1 h2 => h1 (Eq.mpr (congrArg (fun z : V => I.x 3 ∈ near z) (show (m.target (I.x 6)) = (m.target (I.x 7)) from h0)) h2))
    c5633 := cutNNP (fun h0 h1 h2 => h2 (Eq.mp (congrArg (fun z : V => I.x 4 ∈ near z) (show (m.target (I.x 6)) = (m.target (I.x 7)) from h0)) h1))
    c5634 := cutNPN (fun h0 h1 h2 => h1 (Eq.mpr (congrArg (fun z : V => I.x 4 ∈ near z) (show (m.target (I.x 6)) = (m.target (I.x 7)) from h0)) h2))
    c5635 := cutNNP (fun h0 h1 h2 => h2 (Eq.mp (congrArg (fun z : V => I.x 5 ∈ near z) (show (m.target (I.x 6)) = (m.target (I.x 7)) from h0)) h1))
    c5636 := cutNPN (fun h0 h1 h2 => h1 (Eq.mpr (congrArg (fun z : V => I.x 5 ∈ near z) (show (m.target (I.x 6)) = (m.target (I.x 7)) from h0)) h2))
    c5637 := cutNNP (fun h0 h1 h2 => h2 (Eq.mp (congrArg (fun z : V => I.x 6 ∈ near z) (show (m.target (I.x 6)) = (m.target (I.x 7)) from h0)) h1))
    c5638 := cutNPN (fun h0 h1 h2 => h1 (Eq.mpr (congrArg (fun z : V => I.x 6 ∈ near z) (show (m.target (I.x 6)) = (m.target (I.x 7)) from h0)) h2))
    c5639 := cutNNP (fun h0 h1 h2 => h2 (Eq.mp (congrArg (fun z : V => I.x 7 ∈ near z) (show (m.target (I.x 6)) = (m.target (I.x 7)) from h0)) h1))
    c5640 := cutNPN (fun h0 h1 h2 => h1 (Eq.mpr (congrArg (fun z : V => I.x 7 ∈ near z) (show (m.target (I.x 6)) = (m.target (I.x 7)) from h0)) h2))
    c5641 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 0 1 (by decide) h0 h1 h2 h3 h4)
    c5642 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 0 2 (by decide) h0 h1 h2 h3 h4)
    c5643 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 0 3 (by decide) h0 h1 h2 h3 h4)
    c5644 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 0 4 (by decide) h0 h1 h2 h3 h4)
    c5645 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 0 5 (by decide) h0 h1 h2 h3 h4)
    c5648 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 1 2 (by decide) h0 h1 h2 h3 h4)
    c5649 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 1 3 (by decide) h0 h1 h2 h3 h4)
    c5650 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 1 4 (by decide) h0 h1 h2 h3 h4)
    c5651 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 1 5 (by decide) h0 h1 h2 h3 h4)
    c5653 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 1 7 (by decide) h0 h1 h2 h3 h4)
    c5654 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 2 3 (by decide) h0 h1 h2 h3 h4)
    c5655 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 2 4 (by decide) h0 h1 h2 h3 h4)
    c5656 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 2 5 (by decide) h0 h1 h2 h3 h4)
    c5659 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 3 4 (by decide) h0 h1 h2 h3 h4)
    c5660 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 3 5 (by decide) h0 h1 h2 h3 h4)
    c5661 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 3 6 (by decide) h0 h1 h2 h3 h4)
    c5662 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 3 7 (by decide) h0 h1 h2 h3 h4)
    c5663 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 4 5 (by decide) h0 h1 h2 h3 h4)
    c5664 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 4 6 (by decide) h0 h1 h2 h3 h4)
    c5665 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 4 7 (by decide) h0 h1 h2 h3 h4)
    c5666 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 5 6 (by decide) h0 h1 h2 h3 h4)
    c5667 := cutPNNNN (fun h0 h1 h2 h3 h4 => common I 5 7 (by decide) h0 h1 h2 h3 h4)
    c5669 := cutP (fun h0 => h0 I.start.1)
    c5670 := cutP (fun h0 => h0 ((I.pair 0 1).mpr (.inr I.start.2.symm)))
    c5671 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 1 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 4) ≠ 0) (e.trans h0))
           have hz := ((I.pair 2 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 4) ≠ 0) (e.trans h1))
           have le := spareSorted I 1 2 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 4).val ≤ (1 : Fin 4).val) le))
    c5672 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 1 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 4) ≠ 0) (e.trans h0))
           have hz := ((I.pair 2 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 4) ≠ 0) (e.trans h1))
           have le := spareSorted I 1 2 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 4).val ≤ (1 : Fin 4).val) le))
    c5673 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 1 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 4) ≠ 0) (e.trans h0))
           have hz := ((I.pair 2 2).mp h3).resolve_left (fun e => (by decide : (2 : Fin 4) ≠ 0) (e.trans h1))
           have le := spareSorted I 1 2 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 4).val ≤ (2 : Fin 4).val) le))
    c5674 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 4).val < (1 : Fin 4).val)) (by simpa only [show I.r 1 = 1 from h0,show I.r 2 = 0 from h1] using routeSorted I 1 2 (by decide) (by decide) (by decide)))
    c5675 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 1 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 4) ≠ 1) (e.trans h0))
           have hz := ((I.pair 2 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 4) ≠ 1) (e.trans h1))
           have le := spareSorted I 1 2 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 4).val ≤ (0 : Fin 4).val) le))
    c5676 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 1 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 4) ≠ 1) (e.trans h0))
           have hz := ((I.pair 2 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 4) ≠ 1) (e.trans h1))
           have le := spareSorted I 1 2 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 4).val ≤ (0 : Fin 4).val) le))
    c5677 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 1 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 4) ≠ 1) (e.trans h0))
           have hz := ((I.pair 2 2).mp h3).resolve_left (fun e => (by decide : (2 : Fin 4) ≠ 1) (e.trans h1))
           have le := spareSorted I 1 2 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 4).val ≤ (2 : Fin 4).val) le))
  }
theorem rules46 {c} {m : EightWindow c} (I : EightIndex m) : Input46 (value I) := by
  classical
  exact {
    c5678 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 4).val < (2 : Fin 4).val)) (by simpa only [show I.r 1 = 2 from h0,show I.r 2 = 0 from h1] using routeSorted I 1 2 (by decide) (by decide) (by decide)))
    c5679 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (1 : Fin 4).val < (2 : Fin 4).val)) (by simpa only [show I.r 1 = 2 from h0,show I.r 2 = 1 from h1] using routeSorted I 1 2 (by decide) (by decide) (by decide)))
    c5680 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 1 1).mp h2).resolve_left (fun e => (by decide : (1 : Fin 4) ≠ 2) (e.trans h0))
           have hz := ((I.pair 2 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 4) ≠ 2) (e.trans h1))
           have le := spareSorted I 1 2 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (1 : Fin 4).val ≤ (0 : Fin 4).val) le))
    c5681 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 1 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 4) ≠ 2) (e.trans h0))
           have hz := ((I.pair 2 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 4) ≠ 2) (e.trans h1))
           have le := spareSorted I 1 2 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 4).val ≤ (0 : Fin 4).val) le))
    c5682 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 1 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 4) ≠ 2) (e.trans h0))
           have hz := ((I.pair 2 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 4) ≠ 2) (e.trans h1))
           have le := spareSorted I 1 2 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 4).val ≤ (1 : Fin 4).val) le))
    c5683 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 4).val < (3 : Fin 4).val)) (by simpa only [show I.r 1 = 3 from h0,show I.r 2 = 0 from h1] using routeSorted I 1 2 (by decide) (by decide) (by decide)))
    c5684 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (1 : Fin 4).val < (3 : Fin 4).val)) (by simpa only [show I.r 1 = 3 from h0,show I.r 2 = 1 from h1] using routeSorted I 1 2 (by decide) (by decide) (by decide)))
    c5685 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (2 : Fin 4).val < (3 : Fin 4).val)) (by simpa only [show I.r 1 = 3 from h0,show I.r 2 = 2 from h1] using routeSorted I 1 2 (by decide) (by decide) (by decide)))
    c5686 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 1 1).mp h2).resolve_left (fun e => (by decide : (1 : Fin 4) ≠ 3) (e.trans h0))
           have hz := ((I.pair 2 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 4) ≠ 3) (e.trans h1))
           have le := spareSorted I 1 2 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (1 : Fin 4).val ≤ (0 : Fin 4).val) le))
    c5687 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 1 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 4) ≠ 3) (e.trans h0))
           have hz := ((I.pair 2 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 4) ≠ 3) (e.trans h1))
           have le := spareSorted I 1 2 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 4).val ≤ (0 : Fin 4).val) le))
    c5688 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 1 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 4) ≠ 3) (e.trans h0))
           have hz := ((I.pair 2 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 4) ≠ 3) (e.trans h1))
           have le := spareSorted I 1 2 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 4).val ≤ (1 : Fin 4).val) le))
    c5692 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 4).val < (1 : Fin 4).val)) (by simpa only [show I.r 2 = 1 from h0,show I.r 3 = 0 from h1] using routeSorted I 2 3 (by decide) (by decide) (by decide)))
    c5693 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 2 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 4) ≠ 1) (e.trans h0))
           have hz := ((I.pair 3 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 4) ≠ 1) (e.trans h1))
           have le := spareSorted I 2 3 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 4).val ≤ (0 : Fin 4).val) le))
    c5694 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 2 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 4) ≠ 1) (e.trans h0))
           have hz := ((I.pair 3 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 4) ≠ 1) (e.trans h1))
           have le := spareSorted I 2 3 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 4).val ≤ (0 : Fin 4).val) le))
    c5695 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 2 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 4) ≠ 1) (e.trans h0))
           have hz := ((I.pair 3 2).mp h3).resolve_left (fun e => (by decide : (2 : Fin 4) ≠ 1) (e.trans h1))
           have le := spareSorted I 2 3 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 4).val ≤ (2 : Fin 4).val) le))
    c5696 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 4).val < (2 : Fin 4).val)) (by simpa only [show I.r 2 = 2 from h0,show I.r 3 = 0 from h1] using routeSorted I 2 3 (by decide) (by decide) (by decide)))
    c5697 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (1 : Fin 4).val < (2 : Fin 4).val)) (by simpa only [show I.r 2 = 2 from h0,show I.r 3 = 1 from h1] using routeSorted I 2 3 (by decide) (by decide) (by decide)))
    c5698 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 2 1).mp h2).resolve_left (fun e => (by decide : (1 : Fin 4) ≠ 2) (e.trans h0))
           have hz := ((I.pair 3 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 4) ≠ 2) (e.trans h1))
           have le := spareSorted I 2 3 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (1 : Fin 4).val ≤ (0 : Fin 4).val) le))
    c5699 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 2 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 4) ≠ 2) (e.trans h0))
           have hz := ((I.pair 3 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 4) ≠ 2) (e.trans h1))
           have le := spareSorted I 2 3 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 4).val ≤ (0 : Fin 4).val) le))
    c5700 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 2 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 4) ≠ 2) (e.trans h0))
           have hz := ((I.pair 3 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 4) ≠ 2) (e.trans h1))
           have le := spareSorted I 2 3 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 4).val ≤ (1 : Fin 4).val) le))
    c5701 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 4).val < (3 : Fin 4).val)) (by simpa only [show I.r 2 = 3 from h0,show I.r 3 = 0 from h1] using routeSorted I 2 3 (by decide) (by decide) (by decide)))
    c5702 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (1 : Fin 4).val < (3 : Fin 4).val)) (by simpa only [show I.r 2 = 3 from h0,show I.r 3 = 1 from h1] using routeSorted I 2 3 (by decide) (by decide) (by decide)))
    c5703 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (2 : Fin 4).val < (3 : Fin 4).val)) (by simpa only [show I.r 2 = 3 from h0,show I.r 3 = 2 from h1] using routeSorted I 2 3 (by decide) (by decide) (by decide)))
    c5704 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 2 1).mp h2).resolve_left (fun e => (by decide : (1 : Fin 4) ≠ 3) (e.trans h0))
           have hz := ((I.pair 3 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 4) ≠ 3) (e.trans h1))
           have le := spareSorted I 2 3 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (1 : Fin 4).val ≤ (0 : Fin 4).val) le))
    c5705 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 2 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 4) ≠ 3) (e.trans h0))
           have hz := ((I.pair 3 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 4) ≠ 3) (e.trans h1))
           have le := spareSorted I 2 3 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 4).val ≤ (0 : Fin 4).val) le))
    c5706 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 2 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 4) ≠ 3) (e.trans h0))
           have hz := ((I.pair 3 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 4) ≠ 3) (e.trans h1))
           have le := spareSorted I 2 3 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 4).val ≤ (1 : Fin 4).val) le))
    c5707 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 4 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 4) ≠ 0) (e.trans h0))
           have hz := ((I.pair 5 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 4) ≠ 0) (e.trans h1))
           have le := spareSorted I 4 5 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 4).val ≤ (1 : Fin 4).val) le))
    c5708 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 4 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 4) ≠ 0) (e.trans h0))
           have hz := ((I.pair 5 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 4) ≠ 0) (e.trans h1))
           have le := spareSorted I 4 5 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 4).val ≤ (1 : Fin 4).val) le))
    c5709 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 4 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 4) ≠ 0) (e.trans h0))
           have hz := ((I.pair 5 2).mp h3).resolve_left (fun e => (by decide : (2 : Fin 4) ≠ 0) (e.trans h1))
           have le := spareSorted I 4 5 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 4).val ≤ (2 : Fin 4).val) le))
    c5710 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 4).val < (1 : Fin 4).val)) (by simpa only [show I.r 4 = 1 from h0,show I.r 5 = 0 from h1] using routeSorted I 4 5 (by decide) (by decide) (by decide)))
    c5711 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 4 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 4) ≠ 1) (e.trans h0))
           have hz := ((I.pair 5 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 4) ≠ 1) (e.trans h1))
           have le := spareSorted I 4 5 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 4).val ≤ (0 : Fin 4).val) le))
    c5712 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 4 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 4) ≠ 1) (e.trans h0))
           have hz := ((I.pair 5 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 4) ≠ 1) (e.trans h1))
           have le := spareSorted I 4 5 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 4).val ≤ (0 : Fin 4).val) le))
    c5713 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 4 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 4) ≠ 1) (e.trans h0))
           have hz := ((I.pair 5 2).mp h3).resolve_left (fun e => (by decide : (2 : Fin 4) ≠ 1) (e.trans h1))
           have le := spareSorted I 4 5 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 4).val ≤ (2 : Fin 4).val) le))
    c5714 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 4).val < (2 : Fin 4).val)) (by simpa only [show I.r 4 = 2 from h0,show I.r 5 = 0 from h1] using routeSorted I 4 5 (by decide) (by decide) (by decide)))
    c5715 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (1 : Fin 4).val < (2 : Fin 4).val)) (by simpa only [show I.r 4 = 2 from h0,show I.r 5 = 1 from h1] using routeSorted I 4 5 (by decide) (by decide) (by decide)))
    c5716 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 4 1).mp h2).resolve_left (fun e => (by decide : (1 : Fin 4) ≠ 2) (e.trans h0))
           have hz := ((I.pair 5 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 4) ≠ 2) (e.trans h1))
           have le := spareSorted I 4 5 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (1 : Fin 4).val ≤ (0 : Fin 4).val) le))
    c5717 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 4 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 4) ≠ 2) (e.trans h0))
           have hz := ((I.pair 5 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 4) ≠ 2) (e.trans h1))
           have le := spareSorted I 4 5 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 4).val ≤ (0 : Fin 4).val) le))
    c5718 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 4 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 4) ≠ 2) (e.trans h0))
           have hz := ((I.pair 5 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 4) ≠ 2) (e.trans h1))
           have le := spareSorted I 4 5 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 4).val ≤ (1 : Fin 4).val) le))
    c5719 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 4).val < (3 : Fin 4).val)) (by simpa only [show I.r 4 = 3 from h0,show I.r 5 = 0 from h1] using routeSorted I 4 5 (by decide) (by decide) (by decide)))
    c5720 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (1 : Fin 4).val < (3 : Fin 4).val)) (by simpa only [show I.r 4 = 3 from h0,show I.r 5 = 1 from h1] using routeSorted I 4 5 (by decide) (by decide) (by decide)))
    c5721 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (2 : Fin 4).val < (3 : Fin 4).val)) (by simpa only [show I.r 4 = 3 from h0,show I.r 5 = 2 from h1] using routeSorted I 4 5 (by decide) (by decide) (by decide)))
    c5728 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 4).val < (1 : Fin 4).val)) (by simpa only [show I.r 5 = 1 from h0,show I.r 6 = 0 from h1] using routeSorted I 5 6 (by decide) (by decide) (by decide)))
    c5729 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 4) ≠ 1) (e.trans h0))
           have hz := ((I.pair 6 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 4) ≠ 1) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 4).val ≤ (0 : Fin 4).val) le))
    c5730 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 4) ≠ 1) (e.trans h0))
           have hz := ((I.pair 6 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 4) ≠ 1) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 4).val ≤ (0 : Fin 4).val) le))
    c5731 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 4) ≠ 1) (e.trans h0))
           have hz := ((I.pair 6 2).mp h3).resolve_left (fun e => (by decide : (2 : Fin 4) ≠ 1) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 4).val ≤ (2 : Fin 4).val) le))
    c5732 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 4).val < (2 : Fin 4).val)) (by simpa only [show I.r 5 = 2 from h0,show I.r 6 = 0 from h1] using routeSorted I 5 6 (by decide) (by decide) (by decide)))
    c5733 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (1 : Fin 4).val < (2 : Fin 4).val)) (by simpa only [show I.r 5 = 2 from h0,show I.r 6 = 1 from h1] using routeSorted I 5 6 (by decide) (by decide) (by decide)))
    c5734 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 1).mp h2).resolve_left (fun e => (by decide : (1 : Fin 4) ≠ 2) (e.trans h0))
           have hz := ((I.pair 6 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 4) ≠ 2) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (1 : Fin 4).val ≤ (0 : Fin 4).val) le))
    c5735 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 4) ≠ 2) (e.trans h0))
           have hz := ((I.pair 6 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 4) ≠ 2) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 4).val ≤ (0 : Fin 4).val) le))
    c5736 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 4) ≠ 2) (e.trans h0))
           have hz := ((I.pair 6 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 4) ≠ 2) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 4).val ≤ (1 : Fin 4).val) le))
    c5737 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 4).val < (3 : Fin 4).val)) (by simpa only [show I.r 5 = 3 from h0,show I.r 6 = 0 from h1] using routeSorted I 5 6 (by decide) (by decide) (by decide)))
    c5738 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (1 : Fin 4).val < (3 : Fin 4).val)) (by simpa only [show I.r 5 = 3 from h0,show I.r 6 = 1 from h1] using routeSorted I 5 6 (by decide) (by decide) (by decide)))
    c5739 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (2 : Fin 4).val < (3 : Fin 4).val)) (by simpa only [show I.r 5 = 3 from h0,show I.r 6 = 2 from h1] using routeSorted I 5 6 (by decide) (by decide) (by decide)))
    c5740 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 1).mp h2).resolve_left (fun e => (by decide : (1 : Fin 4) ≠ 3) (e.trans h0))
           have hz := ((I.pair 6 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 4) ≠ 3) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (1 : Fin 4).val ≤ (0 : Fin 4).val) le))
    c5741 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 4) ≠ 3) (e.trans h0))
           have hz := ((I.pair 6 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 4) ≠ 3) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 4).val ≤ (0 : Fin 4).val) le))
    c5742 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 5 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 4) ≠ 3) (e.trans h0))
           have hz := ((I.pair 6 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 4) ≠ 3) (e.trans h1))
           have le := spareSorted I 5 6 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 4).val ≤ (1 : Fin 4).val) le))
    c5746 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 4).val < (1 : Fin 4).val)) (by simpa only [show I.r 6 = 1 from h0,show I.r 7 = 0 from h1] using routeSorted I 6 7 (by decide) (by decide) (by decide)))
    c5747 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 4) ≠ 1) (e.trans h0))
           have hz := ((I.pair 7 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 4) ≠ 1) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 4).val ≤ (0 : Fin 4).val) le))
    c5748 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 4) ≠ 1) (e.trans h0))
           have hz := ((I.pair 7 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 4) ≠ 1) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 4).val ≤ (0 : Fin 4).val) le))
    c5749 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 4) ≠ 1) (e.trans h0))
           have hz := ((I.pair 7 2).mp h3).resolve_left (fun e => (by decide : (2 : Fin 4) ≠ 1) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 4).val ≤ (2 : Fin 4).val) le))
    c5750 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 4).val < (2 : Fin 4).val)) (by simpa only [show I.r 6 = 2 from h0,show I.r 7 = 0 from h1] using routeSorted I 6 7 (by decide) (by decide) (by decide)))
    c5751 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (1 : Fin 4).val < (2 : Fin 4).val)) (by simpa only [show I.r 6 = 2 from h0,show I.r 7 = 1 from h1] using routeSorted I 6 7 (by decide) (by decide) (by decide)))
    c5752 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 1).mp h2).resolve_left (fun e => (by decide : (1 : Fin 4) ≠ 2) (e.trans h0))
           have hz := ((I.pair 7 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 4) ≠ 2) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (1 : Fin 4).val ≤ (0 : Fin 4).val) le))
    c5753 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 4) ≠ 2) (e.trans h0))
           have hz := ((I.pair 7 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 4) ≠ 2) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 4).val ≤ (0 : Fin 4).val) le))
    c5754 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 3).mp h2).resolve_left (fun e => (by decide : (3 : Fin 4) ≠ 2) (e.trans h0))
           have hz := ((I.pair 7 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 4) ≠ 2) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (3 : Fin 4).val ≤ (1 : Fin 4).val) le))
    c5755 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (0 : Fin 4).val < (3 : Fin 4).val)) (by simpa only [show I.r 6 = 3 from h0,show I.r 7 = 0 from h1] using routeSorted I 6 7 (by decide) (by decide) (by decide)))
    c5756 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (1 : Fin 4).val < (3 : Fin 4).val)) (by simpa only [show I.r 6 = 3 from h0,show I.r 7 = 1 from h1] using routeSorted I 6 7 (by decide) (by decide) (by decide)))
    c5757 := cutNN (fun h0 h1 => (Nat.not_le_of_lt (by decide : (2 : Fin 4).val < (3 : Fin 4).val)) (by simpa only [show I.r 6 = 3 from h0,show I.r 7 = 2 from h1] using routeSorted I 6 7 (by decide) (by decide) (by decide)))
    c5758 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 1).mp h2).resolve_left (fun e => (by decide : (1 : Fin 4) ≠ 3) (e.trans h0))
           have hz := ((I.pair 7 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 4) ≠ 3) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (1 : Fin 4).val ≤ (0 : Fin 4).val) le))
    c5759 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 4) ≠ 3) (e.trans h0))
           have hz := ((I.pair 7 0).mp h3).resolve_left (fun e => (by decide : (0 : Fin 4) ≠ 3) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 4).val ≤ (0 : Fin 4).val) le))
    c5760 := cutNNNN (fun h0 h1 h2 h3 => (by
           have hu := ((I.pair 6 2).mp h2).resolve_left (fun e => (by decide : (2 : Fin 4) ≠ 3) (e.trans h0))
           have hz := ((I.pair 7 1).mp h3).resolve_left (fun e => (by decide : (1 : Fin 4) ≠ 3) (e.trans h1))
           have le := spareSorted I 6 7 (by decide) (by decide) (by decide) (h0.trans h1.symm)
           rw [← hu,← hz] at le
           exact (by decide : ¬ (2 : Fin 4).val ≤ (1 : Fin 4).val) le))
  }

end Cached8101.OS8Trace
