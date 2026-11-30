import PEqualNP.Research.L_meta_8101.L_meta_8101_OS8Value
namespace Cached8101.OS8Trace
open Restricted Restricted.EightCuts
set_option maxRecDepth 8000
theorem rules12 {c} {m : EightWindow c} (I : EightIndex m) : Input12 (value I) := by
  classical
  exact {
    c1550 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 2 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1553 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 4 3 0 (by decide) h0 h1))
    c1554 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 4 3 1 (by decide) h0 h1))
    c1555 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 4 3 2 (by decide) h0 h1))
    c1557 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 4 3 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1558 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 3 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1561 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 4 3 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1562 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 3 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1566 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 3 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1569 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 4 3 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1570 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 3 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1574 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 3 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1576 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 4 3 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1578 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 3 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1581 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 3 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1582 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 3 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1583 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 3 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1584 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 3 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1585 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 3 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1586 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 3 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1588 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 3 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1589 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 4 5 0 (by decide) h0 h1))
    c1590 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 4 5 1 (by decide) h0 h1))
    c1591 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 4 5 2 (by decide) h0 h1))
    c1593 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 4 5 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1594 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 5 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1595 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 4 5 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1596 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 4 5 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1597 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 4 5 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1598 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 5 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1600 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 4 5 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1601 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 4 5 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1602 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 5 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1604 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 4 5 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1605 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 4 5 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1606 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 5 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1607 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 4 5 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1608 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 4 5 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1610 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 5 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1612 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 4 5 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1614 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 5 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1616 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 4 5 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1617 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 5 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1618 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 5 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1619 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 5 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1620 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 5 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1621 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 5 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1622 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 5 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1625 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 4 6 0 (by decide) h0 h1))
    c1626 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 4 6 1 (by decide) h0 h1))
    c1627 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 4 6 2 (by decide) h0 h1))
    c1629 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 4 6 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1630 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 6 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1631 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 4 6 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1633 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 4 6 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1634 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 6 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1635 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 4 6 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1636 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 4 6 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1637 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 4 6 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1638 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 6 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1640 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 4 6 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1641 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 4 6 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1642 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 6 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1643 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 4 6 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1644 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 4 6 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1646 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 6 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1648 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 4 6 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1650 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 6 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1652 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 4 6 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1653 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 6 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1654 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 6 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1655 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 6 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1656 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 6 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1657 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 6 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1658 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 6 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1661 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 4 7 0 (by decide) h0 h1))
    c1662 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 4 7 1 (by decide) h0 h1))
    c1663 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 4 7 2 (by decide) h0 h1))
    c1665 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 4 7 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1666 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 7 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
  }
theorem rules13 {c} {m : EightWindow c} (I : EightIndex m) : Input13 (value I) := by
  classical
  exact {
    c1667 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 4 7 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1669 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 4 7 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1670 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 7 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1673 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 4 7 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1674 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 7 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1677 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 4 7 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1678 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 7 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1679 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 4 7 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1681 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 4 7 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1682 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 7 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1684 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 4 7 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1686 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 7 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1689 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 7 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1690 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 7 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1691 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 7 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1692 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 7 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1693 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 7 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1694 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 7 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1697 := cutPPPP (fun h0 h1 h2 h3 => (by
           have e : ∀ w : Fin 4, ¬ back I 5 w := by intro w; fin_cases w <;> assumption
           exact e (I.r 5) ((I.pair 5 _).mpr (.inl rfl))))
    c1698 := cutNNN (fun h0 h1 h2 => (Nat.not_lt_of_le (twoBack I {0,1,2} 5 (collect3 0 1 2 h0 h1 h2))) (by decide))
    c1699 := cutNNN (fun h0 h1 h2 => (Nat.not_lt_of_le (twoBack I {0,1,3} 5 (collect3 0 1 3 h0 h1 h2))) (by decide))
    c1700 := cutNNN (fun h0 h1 h2 => (Nat.not_lt_of_le (twoBack I {0,2,3} 5 (collect3 0 2 3 h0 h1 h2))) (by decide))
    c1701 := cutNNN (fun h0 h1 h2 => (Nat.not_lt_of_le (twoBack I {1,2,3} 5 (collect3 1 2 3 h0 h1 h2))) (by decide))
    c1702 := cutPPPP (fun h0 h1 h2 h3 => (by
           have e : ∀ w : Fin 4, ¬ route I 5 w := by intro w; fin_cases w <;> assumption
           exact e (I.r 5) rfl))
    c1703 := cutNN (fun h0 h1 => (by decide : (0 : Fin 4) ≠ 1) (h0.symm.trans h1))
    c1704 := cutNN (fun h0 h1 => (by decide : (0 : Fin 4) ≠ 2) (h0.symm.trans h1))
    c1705 := cutNN (fun h0 h1 => (by decide : (0 : Fin 4) ≠ 3) (h0.symm.trans h1))
    c1706 := cutNN (fun h0 h1 => (by decide : (1 : Fin 4) ≠ 2) (h0.symm.trans h1))
    c1707 := cutNN (fun h0 h1 => (by decide : (1 : Fin 4) ≠ 3) (h0.symm.trans h1))
    c1708 := cutNN (fun h0 h1 => (by decide : (2 : Fin 4) ≠ 3) (h0.symm.trans h1))
    c1709 := cutNP (fun h0 h1 => h1 ((I.pair 5 0).mpr (.inl h0.symm)))
    c1710 := cutNP (fun h0 h1 => h1 ((I.pair 5 1).mpr (.inl h0.symm)))
    c1711 := cutNP (fun h0 h1 => h1 ((I.pair 5 2).mpr (.inl h0.symm)))
    c1712 := cutNP (fun h0 h1 => h1 ((I.pair 5 3).mpr (.inl h0.symm)))
    c1713 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,3,4} (v := m.target (I.x 5)) (collect5 0 1 2 3 4 h0 h1 h2 h3 h4))) (by decide))
    c1714 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,3,5} (v := m.target (I.x 5)) (collect5 0 1 2 3 5 h0 h1 h2 h3 h4))) (by decide))
    c1715 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,3,6} (v := m.target (I.x 5)) (collect5 0 1 2 3 6 h0 h1 h2 h3 h4))) (by decide))
    c1716 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,3,7} (v := m.target (I.x 5)) (collect5 0 1 2 3 7 h0 h1 h2 h3 h4))) (by decide))
    c1717 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,4,5} (v := m.target (I.x 5)) (collect5 0 1 2 4 5 h0 h1 h2 h3 h4))) (by decide))
    c1718 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,4,6} (v := m.target (I.x 5)) (collect5 0 1 2 4 6 h0 h1 h2 h3 h4))) (by decide))
    c1719 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,4,7} (v := m.target (I.x 5)) (collect5 0 1 2 4 7 h0 h1 h2 h3 h4))) (by decide))
    c1720 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,5,6} (v := m.target (I.x 5)) (collect5 0 1 2 5 6 h0 h1 h2 h3 h4))) (by decide))
    c1721 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,5,7} (v := m.target (I.x 5)) (collect5 0 1 2 5 7 h0 h1 h2 h3 h4))) (by decide))
    c1722 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,6,7} (v := m.target (I.x 5)) (collect5 0 1 2 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1723 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,3,4,5} (v := m.target (I.x 5)) (collect5 0 1 3 4 5 h0 h1 h2 h3 h4))) (by decide))
    c1724 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,3,4,6} (v := m.target (I.x 5)) (collect5 0 1 3 4 6 h0 h1 h2 h3 h4))) (by decide))
    c1725 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,3,4,7} (v := m.target (I.x 5)) (collect5 0 1 3 4 7 h0 h1 h2 h3 h4))) (by decide))
    c1726 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,3,5,6} (v := m.target (I.x 5)) (collect5 0 1 3 5 6 h0 h1 h2 h3 h4))) (by decide))
    c1728 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,3,6,7} (v := m.target (I.x 5)) (collect5 0 1 3 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1729 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,4,5,6} (v := m.target (I.x 5)) (collect5 0 1 4 5 6 h0 h1 h2 h3 h4))) (by decide))
    c1730 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,4,5,7} (v := m.target (I.x 5)) (collect5 0 1 4 5 7 h0 h1 h2 h3 h4))) (by decide))
    c1731 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,4,6,7} (v := m.target (I.x 5)) (collect5 0 1 4 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1732 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,5,6,7} (v := m.target (I.x 5)) (collect5 0 1 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1733 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,3,4,5} (v := m.target (I.x 5)) (collect5 0 2 3 4 5 h0 h1 h2 h3 h4))) (by decide))
    c1734 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,3,4,6} (v := m.target (I.x 5)) (collect5 0 2 3 4 6 h0 h1 h2 h3 h4))) (by decide))
    c1735 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,3,4,7} (v := m.target (I.x 5)) (collect5 0 2 3 4 7 h0 h1 h2 h3 h4))) (by decide))
    c1736 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,3,5,6} (v := m.target (I.x 5)) (collect5 0 2 3 5 6 h0 h1 h2 h3 h4))) (by decide))
    c1737 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,3,5,7} (v := m.target (I.x 5)) (collect5 0 2 3 5 7 h0 h1 h2 h3 h4))) (by decide))
    c1738 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,3,6,7} (v := m.target (I.x 5)) (collect5 0 2 3 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1739 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,4,5,6} (v := m.target (I.x 5)) (collect5 0 2 4 5 6 h0 h1 h2 h3 h4))) (by decide))
    c1740 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,4,5,7} (v := m.target (I.x 5)) (collect5 0 2 4 5 7 h0 h1 h2 h3 h4))) (by decide))
    c1741 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,4,6,7} (v := m.target (I.x 5)) (collect5 0 2 4 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1742 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,5,6,7} (v := m.target (I.x 5)) (collect5 0 2 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1743 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,3,4,5,6} (v := m.target (I.x 5)) (collect5 0 3 4 5 6 h0 h1 h2 h3 h4))) (by decide))
    c1744 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,3,4,5,7} (v := m.target (I.x 5)) (collect5 0 3 4 5 7 h0 h1 h2 h3 h4))) (by decide))
    c1745 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,3,4,6,7} (v := m.target (I.x 5)) (collect5 0 3 4 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1746 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,3,5,6,7} (v := m.target (I.x 5)) (collect5 0 3 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1747 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,4,5,6,7} (v := m.target (I.x 5)) (collect5 0 4 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1748 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,3,4,5} (v := m.target (I.x 5)) (collect5 1 2 3 4 5 h0 h1 h2 h3 h4))) (by decide))
    c1749 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,3,4,6} (v := m.target (I.x 5)) (collect5 1 2 3 4 6 h0 h1 h2 h3 h4))) (by decide))
    c1750 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,3,4,7} (v := m.target (I.x 5)) (collect5 1 2 3 4 7 h0 h1 h2 h3 h4))) (by decide))
    c1753 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,3,6,7} (v := m.target (I.x 5)) (collect5 1 2 3 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1754 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,4,5,6} (v := m.target (I.x 5)) (collect5 1 2 4 5 6 h0 h1 h2 h3 h4))) (by decide))
    c1756 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,4,6,7} (v := m.target (I.x 5)) (collect5 1 2 4 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1757 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,5,6,7} (v := m.target (I.x 5)) (collect5 1 2 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1758 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,3,4,5,6} (v := m.target (I.x 5)) (collect5 1 3 4 5 6 h0 h1 h2 h3 h4))) (by decide))
    c1760 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,3,4,6,7} (v := m.target (I.x 5)) (collect5 1 3 4 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1761 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,3,5,6,7} (v := m.target (I.x 5)) (collect5 1 3 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1762 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,4,5,6,7} (v := m.target (I.x 5)) (collect5 1 4 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1763 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {2,3,4,5,6} (v := m.target (I.x 5)) (collect5 2 3 4 5 6 h0 h1 h2 h3 h4))) (by decide))
  }
theorem rules14 {c} {m : EightWindow c} (I : EightIndex m) : Input14 (value I) := by
  classical
  exact {
    c1765 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {2,3,4,6,7} (v := m.target (I.x 5)) (collect5 2 3 4 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1766 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {2,3,5,6,7} (v := m.target (I.x 5)) (collect5 2 3 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1767 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {2,4,5,6,7} (v := m.target (I.x 5)) (collect5 2 4 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1768 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {3,4,5,6,7} (v := m.target (I.x 5)) (collect5 3 4 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1769 := cutPPPP (fun h0 h1 h2 h3 => h0 (thinOfOnly I 5 0 (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim)))
    c1770 := cutPPPP (fun h0 h1 h2 h3 => h0 (thinOfOnly I 5 1 (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim)))
    c1771 := cutPPPP (fun h0 h1 h2 h3 => h0 (thinOfOnly I 5 2 (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim)))
    c1772 := cutPPPP (fun h0 h1 h2 h3 => h0 (thinOfOnly I 5 3 (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim)))
    c1773 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 5 0 0 (by decide) h0 h1))
    c1774 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 5 0 1 (by decide) h0 h1))
    c1780 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 5 0 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1781 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 0 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1783 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 5 0 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1787 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 5 0 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1789 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 0 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1791 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 5 0 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1795 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 5 0 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1797 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 0 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1802 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 0 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1804 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 0 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1805 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 0 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1807 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 0 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1809 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 5 1 0 (by decide) h0 h1))
    c1810 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 5 1 1 (by decide) h0 h1))
    c1811 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 5 1 2 (by decide) h0 h1))
    c1812 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 5 1 3 (by decide) h0 h1))
    c1813 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 1 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1814 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 1 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1815 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 5 1 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1817 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 1 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1818 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 1 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1819 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 5 1 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1820 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 5 1 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1821 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 1 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1822 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 1 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1823 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 5 1 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1825 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 1 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1826 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 1 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1827 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 5 1 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1828 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 5 1 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1829 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 1 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1830 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 1 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1831 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 5 1 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1833 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 1 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1834 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 1 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1837 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 1 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1839 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 1 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1840 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 1 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1841 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 1 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1842 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 1 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1843 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 1 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1844 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 1 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1845 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 5 2 0 (by decide) h0 h1))
    c1846 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 5 2 1 (by decide) h0 h1))
    c1847 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 5 2 2 (by decide) h0 h1))
    c1848 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 5 2 3 (by decide) h0 h1))
    c1849 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 2 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1850 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 2 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1851 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 5 2 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1853 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 2 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1854 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 2 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1855 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 5 2 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1857 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 2 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1858 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 2 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1859 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 5 2 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1861 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 2 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1862 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 2 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1863 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 5 2 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1864 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 5 2 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1865 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 2 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1866 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 2 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1867 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 5 2 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1869 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 2 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1870 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 2 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1871 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 5 2 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1873 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 2 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1875 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 2 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1876 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 2 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1877 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 2 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1878 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 2 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
  }

end Cached8101.OS8Trace
