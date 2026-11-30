import PEqualNP.Research.L_meta_8101.L_meta_8101_OS8Value
namespace Cached8101.OS8Trace
open Restricted Restricted.EightCuts
set_option maxRecDepth 8000
theorem rules3 {c} {m : EightWindow c} (I : EightIndex m) : Input3 (value I) := by
  classical
  exact {
    c554 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 1 4 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c556 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 1 4 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c557 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 1 4 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c558 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 1 4 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c559 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 1 4 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c560 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 1 4 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c561 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 1 4 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c562 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 1 4 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c563 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 1 4 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c564 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 1 4 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c565 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 1 4 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c567 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 1 4 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c569 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 1 4 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c570 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 1 4 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c571 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 1 4 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c572 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 1 4 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c573 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 1 4 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c574 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 1 4 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c575 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 1 4 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c576 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 1 4 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c577 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 1 5 0 (by decide) h0 h1))
    c578 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 1 5 1 (by decide) h0 h1))
    c579 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 1 5 2 (by decide) h0 h1))
    c580 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 1 5 3 (by decide) h0 h1))
    c581 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 1 5 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c582 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 1 5 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c583 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 1 5 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c585 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 1 5 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c586 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 1 5 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c589 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 1 5 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c590 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 1 5 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c593 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 1 5 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c594 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 1 5 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c595 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 1 5 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c596 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 1 5 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c597 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 1 5 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c598 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 1 5 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c599 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 1 5 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c600 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 1 5 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c601 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 1 5 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c602 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 1 5 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c603 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 1 5 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c605 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 1 5 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c606 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 1 5 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c607 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 1 5 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c608 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 1 5 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c609 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 1 5 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c610 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 1 5 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c611 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 1 5 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c613 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 1 6 0 (by decide) h0 h1))
    c614 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 1 6 1 (by decide) h0 h1))
    c615 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 1 6 2 (by decide) h0 h1))
    c617 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 1 6 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c618 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 1 6 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c619 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 1 6 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c621 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 1 6 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c622 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 1 6 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c625 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 1 6 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c626 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 1 6 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c628 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 1 6 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c629 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 1 6 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c630 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 1 6 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c631 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 1 6 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c632 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 1 6 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c633 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 1 6 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c634 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 1 6 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c638 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 1 6 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c641 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 1 6 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c642 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 1 6 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c643 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 1 6 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c644 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 1 6 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c645 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 1 6 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c646 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 1 6 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c647 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 1 6 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c648 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 1 6 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c649 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 1 7 0 (by decide) h0 h1))
    c650 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 1 7 1 (by decide) h0 h1))
    c651 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 1 7 2 (by decide) h0 h1))
    c652 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 1 7 3 (by decide) h0 h1))
    c653 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 1 7 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
  }
theorem rules4 {c} {m : EightWindow c} (I : EightIndex m) : Input4 (value I) := by
  classical
  exact {
    c654 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 1 7 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c657 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 1 7 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c658 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 1 7 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c660 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 1 7 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c661 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 1 7 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c662 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 1 7 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c664 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 1 7 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c665 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 1 7 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c666 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 1 7 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c667 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 1 7 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c668 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 1 7 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c669 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 1 7 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c670 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 1 7 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c672 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 1 7 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c674 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 1 7 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c675 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 1 7 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c677 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 1 7 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c679 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 1 7 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c681 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 1 7 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c682 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 1 7 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c683 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 1 7 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c685 := cutPPPP (fun h0 h1 h2 h3 => (by
           have e : ∀ w : Fin 4, ¬ back I 2 w := by intro w; fin_cases w <;> assumption
           exact e (I.r 2) ((I.pair 2 _).mpr (.inl rfl))))
    c686 := cutNNN (fun h0 h1 h2 => (Nat.not_lt_of_le (twoBack I {0,1,2} 2 (collect3 0 1 2 h0 h1 h2))) (by decide))
    c687 := cutNNN (fun h0 h1 h2 => (Nat.not_lt_of_le (twoBack I {0,1,3} 2 (collect3 0 1 3 h0 h1 h2))) (by decide))
    c688 := cutNNN (fun h0 h1 h2 => (Nat.not_lt_of_le (twoBack I {0,2,3} 2 (collect3 0 2 3 h0 h1 h2))) (by decide))
    c689 := cutNNN (fun h0 h1 h2 => (Nat.not_lt_of_le (twoBack I {1,2,3} 2 (collect3 1 2 3 h0 h1 h2))) (by decide))
    c690 := cutPPPP (fun h0 h1 h2 h3 => (by
           have e : ∀ w : Fin 4, ¬ route I 2 w := by intro w; fin_cases w <;> assumption
           exact e (I.r 2) rfl))
    c691 := cutNN (fun h0 h1 => (by decide : (0 : Fin 4) ≠ 1) (h0.symm.trans h1))
    c692 := cutNN (fun h0 h1 => (by decide : (0 : Fin 4) ≠ 2) (h0.symm.trans h1))
    c693 := cutNN (fun h0 h1 => (by decide : (0 : Fin 4) ≠ 3) (h0.symm.trans h1))
    c694 := cutNN (fun h0 h1 => (by decide : (1 : Fin 4) ≠ 2) (h0.symm.trans h1))
    c695 := cutNN (fun h0 h1 => (by decide : (1 : Fin 4) ≠ 3) (h0.symm.trans h1))
    c696 := cutNN (fun h0 h1 => (by decide : (2 : Fin 4) ≠ 3) (h0.symm.trans h1))
    c697 := cutNP (fun h0 h1 => h1 ((I.pair 2 0).mpr (.inl h0.symm)))
    c698 := cutNP (fun h0 h1 => h1 ((I.pair 2 1).mpr (.inl h0.symm)))
    c699 := cutNP (fun h0 h1 => h1 ((I.pair 2 2).mpr (.inl h0.symm)))
    c700 := cutNP (fun h0 h1 => h1 ((I.pair 2 3).mpr (.inl h0.symm)))
    c702 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,1,2,4} 2 (by decide) (collect4 0 1 2 4 h0 h1 h2 h3))) (by decide))
    c703 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,1,2,5} 2 (by decide) (collect4 0 1 2 5 h0 h1 h2 h3))) (by decide))
    c704 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,1,2,6} 2 (by decide) (collect4 0 1 2 6 h0 h1 h2 h3))) (by decide))
    c705 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,1,2,7} 2 (by decide) (collect4 0 1 2 7 h0 h1 h2 h3))) (by decide))
    c706 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,1,3,4} 2 (by decide) (collect4 0 1 3 4 h0 h1 h2 h3))) (by decide))
    c707 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,1,3,5} 2 (by decide) (collect4 0 1 3 5 h0 h1 h2 h3))) (by decide))
    c708 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,1,3,6} 2 (by decide) (collect4 0 1 3 6 h0 h1 h2 h3))) (by decide))
    c709 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,1,3,7} 2 (by decide) (collect4 0 1 3 7 h0 h1 h2 h3))) (by decide))
    c710 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,1,4,5} 2 (by decide) (collect4 0 1 4 5 h0 h1 h2 h3))) (by decide))
    c711 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,1,4,6} 2 (by decide) (collect4 0 1 4 6 h0 h1 h2 h3))) (by decide))
    c712 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,1,4,7} 2 (by decide) (collect4 0 1 4 7 h0 h1 h2 h3))) (by decide))
    c713 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,1,5,6} 2 (by decide) (collect4 0 1 5 6 h0 h1 h2 h3))) (by decide))
    c714 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,1,5,7} 2 (by decide) (collect4 0 1 5 7 h0 h1 h2 h3))) (by decide))
    c715 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,1,6,7} 2 (by decide) (collect4 0 1 6 7 h0 h1 h2 h3))) (by decide))
    c716 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,2,3,4} 2 (by decide) (collect4 0 2 3 4 h0 h1 h2 h3))) (by decide))
    c717 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,2,3,5} 2 (by decide) (collect4 0 2 3 5 h0 h1 h2 h3))) (by decide))
    c719 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,2,3,7} 2 (by decide) (collect4 0 2 3 7 h0 h1 h2 h3))) (by decide))
    c720 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,2,4,5} 2 (by decide) (collect4 0 2 4 5 h0 h1 h2 h3))) (by decide))
    c721 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,2,4,6} 2 (by decide) (collect4 0 2 4 6 h0 h1 h2 h3))) (by decide))
    c722 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,2,4,7} 2 (by decide) (collect4 0 2 4 7 h0 h1 h2 h3))) (by decide))
    c723 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,2,5,6} 2 (by decide) (collect4 0 2 5 6 h0 h1 h2 h3))) (by decide))
    c724 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,2,5,7} 2 (by decide) (collect4 0 2 5 7 h0 h1 h2 h3))) (by decide))
    c726 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,3,4,5} 2 (by decide) (collect4 0 3 4 5 h0 h1 h2 h3))) (by decide))
    c727 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,3,4,6} 2 (by decide) (collect4 0 3 4 6 h0 h1 h2 h3))) (by decide))
    c728 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,3,4,7} 2 (by decide) (collect4 0 3 4 7 h0 h1 h2 h3))) (by decide))
    c729 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,3,5,6} 2 (by decide) (collect4 0 3 5 6 h0 h1 h2 h3))) (by decide))
    c730 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,3,5,7} 2 (by decide) (collect4 0 3 5 7 h0 h1 h2 h3))) (by decide))
    c731 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,3,6,7} 2 (by decide) (collect4 0 3 6 7 h0 h1 h2 h3))) (by decide))
    c732 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,4,5,6} 2 (by decide) (collect4 0 4 5 6 h0 h1 h2 h3))) (by decide))
    c733 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,4,5,7} 2 (by decide) (collect4 0 4 5 7 h0 h1 h2 h3))) (by decide))
    c734 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,4,6,7} 2 (by decide) (collect4 0 4 6 7 h0 h1 h2 h3))) (by decide))
    c735 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,5,6,7} 2 (by decide) (collect4 0 5 6 7 h0 h1 h2 h3))) (by decide))
    c737 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,2,3,5} 2 (by decide) (collect4 1 2 3 5 h0 h1 h2 h3))) (by decide))
    c738 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,2,3,6} 2 (by decide) (collect4 1 2 3 6 h0 h1 h2 h3))) (by decide))
    c739 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,2,3,7} 2 (by decide) (collect4 1 2 3 7 h0 h1 h2 h3))) (by decide))
    c740 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,2,4,5} 2 (by decide) (collect4 1 2 4 5 h0 h1 h2 h3))) (by decide))
    c741 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,2,4,6} 2 (by decide) (collect4 1 2 4 6 h0 h1 h2 h3))) (by decide))
    c743 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,2,5,6} 2 (by decide) (collect4 1 2 5 6 h0 h1 h2 h3))) (by decide))
    c744 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,2,5,7} 2 (by decide) (collect4 1 2 5 7 h0 h1 h2 h3))) (by decide))
    c745 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,2,6,7} 2 (by decide) (collect4 1 2 6 7 h0 h1 h2 h3))) (by decide))
    c746 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,3,4,5} 2 (by decide) (collect4 1 3 4 5 h0 h1 h2 h3))) (by decide))
    c747 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,3,4,6} 2 (by decide) (collect4 1 3 4 6 h0 h1 h2 h3))) (by decide))
    c748 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,3,4,7} 2 (by decide) (collect4 1 3 4 7 h0 h1 h2 h3))) (by decide))
  }
theorem rules5 {c} {m : EightWindow c} (I : EightIndex m) : Input5 (value I) := by
  classical
  exact {
    c749 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,3,5,6} 2 (by decide) (collect4 1 3 5 6 h0 h1 h2 h3))) (by decide))
    c750 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,3,5,7} 2 (by decide) (collect4 1 3 5 7 h0 h1 h2 h3))) (by decide))
    c751 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,3,6,7} 2 (by decide) (collect4 1 3 6 7 h0 h1 h2 h3))) (by decide))
    c752 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,4,5,6} 2 (by decide) (collect4 1 4 5 6 h0 h1 h2 h3))) (by decide))
    c753 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,4,5,7} 2 (by decide) (collect4 1 4 5 7 h0 h1 h2 h3))) (by decide))
    c754 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,4,6,7} 2 (by decide) (collect4 1 4 6 7 h0 h1 h2 h3))) (by decide))
    c755 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,5,6,7} 2 (by decide) (collect4 1 5 6 7 h0 h1 h2 h3))) (by decide))
    c756 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {2,3,4,5} 2 (by decide) (collect4 2 3 4 5 h0 h1 h2 h3))) (by decide))
    c757 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {2,3,4,6} 2 (by decide) (collect4 2 3 4 6 h0 h1 h2 h3))) (by decide))
    c758 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {2,3,4,7} 2 (by decide) (collect4 2 3 4 7 h0 h1 h2 h3))) (by decide))
    c759 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {2,3,5,6} 2 (by decide) (collect4 2 3 5 6 h0 h1 h2 h3))) (by decide))
    c760 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {2,3,5,7} 2 (by decide) (collect4 2 3 5 7 h0 h1 h2 h3))) (by decide))
    c761 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {2,3,6,7} 2 (by decide) (collect4 2 3 6 7 h0 h1 h2 h3))) (by decide))
    c762 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {2,4,5,6} 2 (by decide) (collect4 2 4 5 6 h0 h1 h2 h3))) (by decide))
    c763 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {2,4,5,7} 2 (by decide) (collect4 2 4 5 7 h0 h1 h2 h3))) (by decide))
    c764 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {2,4,6,7} 2 (by decide) (collect4 2 4 6 7 h0 h1 h2 h3))) (by decide))
    c765 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {2,5,6,7} 2 (by decide) (collect4 2 5 6 7 h0 h1 h2 h3))) (by decide))
    c766 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {3,4,5,6} 2 (by decide) (collect4 3 4 5 6 h0 h1 h2 h3))) (by decide))
    c767 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {3,4,5,7} 2 (by decide) (collect4 3 4 5 7 h0 h1 h2 h3))) (by decide))
    c768 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {3,4,6,7} 2 (by decide) (collect4 3 4 6 7 h0 h1 h2 h3))) (by decide))
    c769 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {3,5,6,7} 2 (by decide) (collect4 3 5 6 7 h0 h1 h2 h3))) (by decide))
    c770 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {4,5,6,7} 2 (by decide) (collect4 4 5 6 7 h0 h1 h2 h3))) (by decide))
    c771 := cutPPPP (fun h0 h1 h2 h3 => h0 (thinOfOnly I 2 0 (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim)))
    c772 := cutPPPP (fun h0 h1 h2 h3 => h0 (thinOfOnly I 2 1 (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim)))
    c773 := cutPPPP (fun h0 h1 h2 h3 => h0 (thinOfOnly I 2 2 (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim)))
    c774 := cutPPPP (fun h0 h1 h2 h3 => h0 (thinOfOnly I 2 3 (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim)))
    c775 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 2 0 0 (by decide) h0 h1))
    c776 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 2 0 1 (by decide) h0 h1))
    c782 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 2 0 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c785 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 0 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c787 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 0 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c789 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 0 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c791 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 0 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c793 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 0 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c795 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 0 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c797 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 0 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c799 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 0 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c804 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 0 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c806 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 0 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c807 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 0 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c809 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 0 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c811 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 2 1 0 (by decide) h0 h1))
    c812 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 2 1 1 (by decide) h0 h1))
    c813 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 2 1 2 (by decide) h0 h1))
    c814 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 2 1 3 (by decide) h0 h1))
    c817 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 1 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c818 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 2 1 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c821 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 1 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c825 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 1 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c827 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 1 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c828 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 1 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c829 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 1 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c830 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 2 1 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c831 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 1 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c832 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 1 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c833 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 1 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c834 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 2 1 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c835 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 1 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c836 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 1 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c837 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 1 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c838 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 2 1 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c839 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 1 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c840 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 1 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c841 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 1 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c842 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 1 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c843 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 1 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c844 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 1 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c845 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 1 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c846 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 1 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c847 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 2 3 0 (by decide) h0 h1))
    c848 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 2 3 1 (by decide) h0 h1))
    c849 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 2 3 2 (by decide) h0 h1))
    c850 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 2 3 3 (by decide) h0 h1))
    c851 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 3 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c852 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 3 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c853 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 3 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c854 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 2 3 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c855 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 3 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c856 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 3 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c857 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 3 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
  }

end Cached8101.OS8Trace
