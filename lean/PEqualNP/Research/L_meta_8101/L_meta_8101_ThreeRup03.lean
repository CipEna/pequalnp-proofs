import PEqualNP.Research.L_meta_8101.L_meta_8101_ThreeRup02

namespace Cached8101.ThreeBackup

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d2649 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 42 ∨ ¬ v 73 ∨ v 45 ∨ ¬ v 35 ∨ v 61 ∨ ¬ v 49 ∨ v 59 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b47 : ¬ v 47 := u4x2 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b49)
  have b40 : ¬ v 40 := u4x2 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b42)
  have b44 : v 44 := u6x5 (d1517 v h) b59 b45 b6 b47 b87
  have b37 : v 37 := u4x0 h.g5.c1069 b40 (neg2 b73) b61
  exact u4x4 h.g3.c536 (neg2 b37) (neg2 b42) (neg2 b44) (neg2 b49)

theorem d2653 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 31 ∨ v 61 ∨ v 59 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  have b33 : v 33 := u4x1 h.g5.c958 b30 b59 b61
  have b37 : ¬ v 37 := u3x0 (d1784 v h) (neg2 b38) (neg2 b5)
  have b40 : ¬ v 40 := u4x3 h.g2.c475 (neg2 b31) (neg2 b33) (neg2 b38)
  exact u4x4 h.g5.c1066 b37 b40 b59 b61

theorem d2660 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 74 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b38 : v 38 := u4x0 h.g5.c1082 b63 b41 (neg2 b74)
  have b39 : v 39 := u4x0 h.g6.c1109 b66 b41 (neg2 b74)
  exact u4x4 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b38) (neg2 b39)

theorem d2663 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 42 ∨ ¬ v 39 ∨ ¬ v 91 ∨ ¬ v 89 ∨ v 63 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b32 : ¬ v 32 := u4x0 h.g2.c480 (neg2 b35) (neg2 b39) (neg2 b42)
  exact u3x3 h.g8.c1433 (neg2 b91) (neg2 b70) b32

theorem d2666 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 48 ∨ v 29 ∨ ¬ v 70 ∨ ¬ v 35 ∨ v 43 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b33 : v 33 := u4x1 h.g5.c934 b29 (neg2 b70) b62
  have b47 : v 47 := u4x1 h.g6.c1153 b43 b48 b62
  exact u4x4 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b47) (neg2 b49)

theorem d2679 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 45 ∨ v 49 ∨ ¬ v 89 ∨ v 59 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  exact u6x6 (d1596 v h) b59 b49 (neg2 b5) (neg2 b45) (neg2 b24) (neg2 b68)

theorem d2696 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 14 ∨ ¬ v 92 ∨ ¬ v 31 ∨ ¬ v 88 ∨ v 59 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b67 : v 67 := u3x0 (d1866 v h) b14 b8
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  exact u5x5 (d2638 v h) (neg2 b31) (neg2 b24) b59 (neg2 b5) b61

theorem d2722 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 89 ∨ ¬ v 92 ∨ ¬ v 8 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b46 : v 46 := u3x2 h.g8.c1443 (neg2 b92) (neg2 b77)
  have b45 : v 45 := u3x2 h.g7.c1418 (neg2 b89) (neg2 b77)
  exact u4x4 h.g1.c243 (neg2 b6) (neg2 b8) (neg2 b45) (neg2 b46)

theorem d2727 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 88 ∨ ¬ v 91 ∨ ¬ v 8 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b45 : v 45 := u3x2 h.g7.c1410 (neg2 b88) (neg2 b76)
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  exact u4x4 h.g1.c243 (neg2 b6) (neg2 b8) (neg2 b45) (neg2 b46)

theorem d2732 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 46 ∨ ¬ v 91 ∨ v 31 ∨ ¬ v 49 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b35 : v 35 := u4x3 h.g5.c972 b31 b63 (neg2 b70)
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  exact u4x4 h.g2.c501 (neg2 b32) (neg2 b35) (neg2 b46) (neg2 b49)

theorem d2733 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 33 ∨ v 61 ∨ ¬ v 11 ∨ ¬ v 34 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b37 : ¬ v 37 := u3x0 (d1787 v h) (neg2 b11) (neg2 b41)
  have b40 : ¬ v 40 := u4x2 h.g2.c481 (neg2 b33) (neg2 b34) (neg2 b41)
  exact u4x4 h.g5.c1066 b37 b40 b59 b61

theorem d2741 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 13 ∨ v 6 ∨ ¬ v 48 ∨ v 59 ∨ v 31 ∨ ¬ v 49 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u3x0 h.g7.c1408 (neg2 b70) b31
  have b35 : v 35 := u4x3 h.g5.c972 b31 b63 (neg2 b70)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b34 : ¬ v 34 := u4x0 h.g2.c504 (neg2 b35) (neg2 b48) (neg2 b49)
  have b30 : ¬ v 30 := u3x1 (d1782 v h) (neg2 b13) (neg2 b35)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b33 : v 33 := u4x1 h.g5.c964 b30 b34 b61
  have b47 : v 47 := u4x1 h.g6.c1174 b44 b59 b61
  exact u4x4 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b47) (neg2 b49)

theorem d2758 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 61 ∨ ¬ v 92 ∨ ¬ v 88 ∨ ¬ v 48 ∨ ¬ v 7 ∨ ¬ v 31 ∨ ¬ v 49 ∨ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b44 : ¬ v 44 := u3x0 (d1793 v h) (neg2 b11) (neg2 b48)
  have b46 : ¬ v 46 := u4x2 h.g0.c122 (neg2 b7) (neg2 b11) (neg2 b48)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b45 : v 45 := u3x2 h.g7.c1410 (neg2 b88) (neg2 b76)
  have b47 : v 47 := u4x1 h.g6.c1177 b44 (neg2 b76) b61
  have b34 : ¬ v 34 := u4x1 h.g2.c497 (neg2 b31) (neg2 b45) (neg2 b48)
  have b35 : ¬ v 35 := u4x1 h.g2.c498 (neg2 b31) (neg2 b45) (neg2 b49)
  have b33 : ¬ v 33 := u4x1 h.g2.c496 (neg2 b31) (neg2 b45) (neg2 b47)
  exact u4x4 h.g5.c939 b29 b33 b34 b35

theorem d2764 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 89 ∨ v 62 ∨ v 59 ∨ ¬ v 91 ∨ ¬ v 48 ∨ ¬ v 7 ∨ ¬ v 31 ∨ ¬ v 49 ∨ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b46 : ¬ v 46 := u4x2 h.g0.c123 (neg2 b7) (neg2 b13) (neg2 b49)
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b47 : v 47 := u4x1 h.g6.c1175 b44 b59 (neg2 b77)
  have b45 : v 45 := u3x2 h.g7.c1418 (neg2 b89) (neg2 b77)
  have b34 : ¬ v 34 := u4x1 h.g2.c497 (neg2 b31) (neg2 b45) (neg2 b48)
  have b33 : ¬ v 33 := u4x1 h.g2.c496 (neg2 b31) (neg2 b45) (neg2 b47)
  exact u4x4 h.g5.c937 b29 b33 b34 b62

theorem d2778 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 44 ∨ v 43 ∨ v 12 ∨ ¬ v 88 ∨ v 60 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  have b61 : v 61 := u4x3 h.g6.c1177 b44 b47 (neg2 b76)
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b45 : v 45 := u3x2 h.g7.c1410 (neg2 b88) (neg2 b76)
  have b8 : v 8 := u3x2 (d1871 v h) (neg2 b61) b12
  have b6 : v 6 := u3x2 (d1862 v h) (neg2 b61) b12
  exact u4x4 h.g1.c243 (neg2 b6) (neg2 b8) (neg2 b45) (neg2 b46)

theorem d2797 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 47 ∨ ¬ v 92 ∨ ¬ v 45 ∨ ¬ v 46 ∨ ¬ v 88 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b32 : ¬ v 32 := u4x0 h.g2.c499 (neg2 b33) (neg2 b46) (neg2 b47)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d2836 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 65 ∨ v 60 ∨ ¬ v 47 ∨ ¬ v 46 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b19 : ¬ v 19 := u4x1 h.g1.c352 (neg2 b18) (neg2 b46) (neg2 b47)
  exact u4x4 h.g4.c770 b15 b19 b60 (neg2 b65)

theorem d2849 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 67 ∨ ¬ v 14 ∨ ¬ v 35 ∨ v 66 ∨ v 61 ∨ ¬ v 33 ∨ ¬ v 49 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b42 : v 42 := u4x3 h.g6.c1104 b39 b66 b67
  have b74 : ¬ v 74 := u4x3 h.g6.c1103 b39 b66 b67
  have b73 : ¬ v 73 := u7x2 (d2593 v h) (neg2 b33) (neg2 b35) b48 (neg2 b42) (neg2 b49) b61
  have b36 : ¬ v 36 := u3x0 (d1824 v h) (neg2 b42) (neg2 b14)
  have b72 : v 72 := u3x0 h.g8.c1446 b73 b74
  exact u2x2 (d1876 v h) (neg2 b72) b36

theorem d2850 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 35 ∨ ¬ v 89 ∨ v 61 ∨ ¬ v 33 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b37 : ¬ v 37 := u3x0 (d1785 v h) (neg2 b39) (neg2 b7)
  have b38 : ¬ v 38 := u4x2 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b39)
  have b72 : ¬ v 72 := u2x0 (d1882 v h) b37
  exact u9x9 (d2627 v h) b38 (neg2 b33) (neg2 b35) b48 (neg2 b49) (neg2 b89) b61 b63 b72

theorem d2851 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 26 ∨ ¬ v 35 ∨ ¬ v 89 ∨ v 61 ∨ ¬ v 92 ∨ ¬ v 33 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b38 : v 38 := u9x0 (d2627 v h) (neg2 b33) (neg2 b35) b48 (neg2 b49) (neg2 b89) b61 b63 b72
  exact u8x8 (d2623 v h) (neg2 b38) (neg2 b26) (neg2 b24) (neg2 b92) b61 (neg2 b7) (neg2 b5) b72

theorem d2852 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 19 ∨ v 78 ∨ ¬ v 35 ∨ v 66 ∨ ¬ v 18 ∨ ¬ v 92 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b53 : ¬ v 53 := u4x2 h.g1.c373 (neg2 b18) (neg2 b19) (neg2 b54)
  have b56 : ¬ v 56 := u4x3 h.g3.c524 (neg2 b33) (neg2 b35) (neg2 b54)
  exact u5x5 (d2415 v h) b53 b56 b78 b66 (neg2 b92)

theorem d2853 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 35 ∨ ¬ v 89 ∨ v 66 ∨ ¬ v 18 ∨ ¬ v 44 ∨ v 61 ∨ ¬ v 92 ∨ ¬ v 33 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b39 : ¬ v 39 := u10x0 (d2850 v h) (neg2 b35) (neg2 b89) b61 (neg2 b33) (neg2 b49) b63 (neg2 b7) (neg2 b5) b48
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b80 : ¬ v 80 := u5x0 (d2157 v h) (neg2 b7) (neg2 b92) (neg2 b5) (neg2 b89)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b67 : v 67 := u9x1 (d2849 v h) b39 (neg2 b14) (neg2 b35) b66 b61 (neg2 b33) (neg2 b49) b48
  have b26 : v 26 := u4x1 h.g4.c880 b23 (neg2 b67) b61
  have b72 : v 72 := u12x0 (d2851 v h) (neg2 b26) (neg2 b35) (neg2 b89) b61 (neg2 b92) (neg2 b33) (neg2 b49) b63 (neg2 b7) (neg2 b5) b48
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b37 : v 37 := u2x1 (d1882 v h) (neg2 b72)
  have b78 : ¬ v 78 := u2x0 (d1616 v h) (neg2 b72)
  have b42 : ¬ v 42 := u3x1 (d1824 v h) (neg2 b36) (neg2 b14)
  have b38 : ¬ v 38 := u3x1 (d1784 v h) (neg2 b37) (neg2 b5)
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b64 : v 64 := u4x2 h.g5.c1086 b38 (neg2 b72) b42
  have b41 : v 41 := u4x2 h.g5.c1092 b38 (neg2 b72) b42
  have b19 : v 19 := u4x1 h.g4.c799 b16 (neg2 b64) b61
  have b54 : ¬ v 54 := u8x0 (d2852 v h) (neg2 b19) b78 (neg2 b35) b66 (neg2 b18) (neg2 b92) (neg2 b33)
  have b51 : v 51 := u4x0 h.g7.c1285 b54 (neg2 b79) b61
  have b52 : ¬ v 52 := u3x1 (d1796 v h) (neg2 b5) (neg2 b51)
  have b55 : ¬ v 55 := u4x3 h.g3.c556 (neg2 b37) (neg2 b41) (neg2 b51)
  have b56 : ¬ v 56 := u4x3 h.g3.c578 (neg2 b44) (neg2 b49) (neg2 b51)
  exact u4x4 h.g7.c1317 b52 b54 b55 b56

theorem d2854 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 89 ∨ v 66 ∨ ¬ v 18 ∨ ¬ v 44 ∨ ¬ v 92 ∨ ¬ v 33 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b39 : ¬ v 39 := u10x0 (d2850 v h) (neg2 b35) (neg2 b89) b61 (neg2 b33) (neg2 b49) b63 (neg2 b7) (neg2 b5) b48
  have b14 : ¬ v 14 := u14x0 (d2853 v h) (neg2 b35) (neg2 b89) b66 (neg2 b18) (neg2 b44) b61 (neg2 b92) (neg2 b33) (neg2 b49) b63 (neg2 b7) (neg2 b5) b48
  have b67 : v 67 := u3x0 (d1866 v h) b14 b8
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b26 : v 26 := u4x1 h.g4.c880 b23 (neg2 b67) b61
  have b42 : v 42 := u5x1 (d2428 v h) b39 (neg2 b12) b66 (neg2 b92)
  have b72 : v 72 := u12x0 (d2851 v h) (neg2 b26) (neg2 b35) (neg2 b89) b61 (neg2 b92) (neg2 b33) (neg2 b49) b63 (neg2 b7) (neg2 b5) b48
  have b37 : ¬ v 37 := u4x0 h.g3.c536 (neg2 b42) (neg2 b44) (neg2 b49)
  exact u2x2 (d1882 v h) (neg2 b72) b37

theorem d2855 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 40 ∨ ¬ v 42 ∨ ¬ v 19 ∨ ¬ v 34 ∨ ¬ v 64 ∨ v 66 ∨ ¬ v 65 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b55 : ¬ v 55 := u4x3 h.g3.c523 (neg2 b33) (neg2 b34) (neg2 b54)
  have b56 : ¬ v 56 := u4x3 h.g3.c566 (neg2 b40) (neg2 b42) (neg2 b54)
  exact u7x7 (d1905 v h) b66 (neg2 b19) (neg2 b64) b56 (neg2 b65) b55 (neg2 b54)

theorem d2856 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 66 ∨ ¬ v 92 ∨ ¬ v 33 ∨ ¬ v 49 ∨ v 31 ∨ v 63 ∨ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b45 : ¬ v 45 := u6x0 (d2378 v h) b47 b61 (neg2 b92) (neg2 b7) (neg2 b5)
  have b65 : v 65 := u4x3 h.g6.c1189 b45 b63 b48
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b80 : ¬ v 80 := u5x0 (d2157 v h) (neg2 b7) (neg2 b92) (neg2 b5) (neg2 b89)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b35 : ¬ v 35 := u13x0 (d2854 v h) (neg2 b89) b66 (neg2 b18) (neg2 b44) (neg2 b92) (neg2 b33) (neg2 b49) b63 (neg2 b7) (neg2 b5) b8 b48
  have b69 : v 69 := u5x3 (d1998 v h) b31 (neg2 b89) b35 b63
  have b64 : v 64 := u4x2 h.g5.c969 b31 b63 b35
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b19 : v 19 := u4x1 h.g4.c799 b16 (neg2 b64) b61
  have b32 : ¬ v 32 := u6x5 (d2376 v h) (neg2 b65) (neg2 b7) (neg2 b92) (neg2 b33) (neg2 b34)
  have b12 : ¬ v 12 := u3x1 (d1817 v h) (neg2 b34) (neg2 b29)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b72 : ¬ v 72 := u3x0 (d2150 v h) (neg2 b30) (neg2 b29)
  have b67 : v 67 := u4x2 h.g5.c1005 b32 (neg2 b69) b35
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b26 : v 26 := u4x1 h.g4.c880 b23 (neg2 b67) b61
  have b38 : ¬ v 38 := u8x0 (d2623 v h) (neg2 b26) (neg2 b24) (neg2 b92) b61 (neg2 b7) (neg2 b5) b72
  have b74 : ¬ v 74 := u3x1 h.g7.c1417 (neg2 b89) b38
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b42 : v 42 := u4x3 h.g5.c1080 b38 b63 (neg2 b73)
  have b40 : v 40 := u9x2 (d2409 v h) (neg2 b42) b61 (neg2 b49) b47 (neg2 b14) (neg2 b19) (neg2 b18) (neg2 b92)
  have b54 : ¬ v 54 := u9x0 (d2855 v h) (neg2 b40) (neg2 b42) (neg2 b19) (neg2 b34) (neg2 b64) b66 (neg2 b65) (neg2 b33)
  have b51 : v 51 := u4x0 h.g7.c1285 b54 (neg2 b79) b61
  have b56 : v 56 := u4x3 h.g6.c1260 b50 b54 (neg2 b79)
  exact u4x4 h.g3.c578 (neg2 b44) (neg2 b49) (neg2 b51) (neg2 b56)

theorem d2857 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 77 ∨ ¬ v 65 ∨ v 45 ∨ ¬ v 92 ∨ ¬ v 49 ∨ v 31 ∨ v 87 ∨ v 47 ∨ ¬ v 7 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b43 : v 43 := u7x4 (d2412 v h) b48 b45 b89 (neg2 b7) b47 (neg2 b92)
  have b76 : ¬ v 76 := u6x2 (d2414 v h) b45 b89 (neg2 b7) b47 (neg2 b92)
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b75 : v 75 := u3x0 h.g8.c1447 b76 b77
  have b59 : ¬ v 59 := u3x0 (d1869 v h) b14 b8
  have b69 : v 69 := u8x7 (d2643 v h) b70 (neg2 b92) (neg2 b19) (neg2 b18) b59 b61 (neg2 b7)
  have b30 : v 30 := u7x0 (d2311 v h) b70 (neg2 b19) (neg2 b18) b61 (neg2 b92) b59
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  exact u3x3 (d1712 v h) (neg2 b75) (neg2 b30) (neg2 b29)

theorem d2858 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 33 ∨ ¬ v 49 ∨ v 31 ∨ v 63 ∨ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b45 : ¬ v 45 := u6x0 (d2378 v h) b47 b61 (neg2 b92) (neg2 b7) (neg2 b5)
  have b65 : v 65 := u4x3 h.g6.c1189 b45 b63 b48
  have b77 : ¬ v 77 := u4x3 h.g6.c1190 b45 b63 b48
  have b89 : v 89 := u12x0 (d2857 v h) b77 (neg2 b65) b45 (neg2 b92) (neg2 b49) b31 b87 b47 (neg2 b7) b8 b48
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b66 : v 66 := u12x1 (d2856 v h) (neg2 b89) (neg2 b92) (neg2 b33) (neg2 b49) b31 b63 b47 (neg2 b7) (neg2 b5) b8 b48
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  exact u2x2 (d1880 v h) (neg2 b66) b23

theorem d2859 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 71 ∨ v 66 ∨ ¬ v 91 ∨ ¬ v 49 ∨ v 31 ∨ v 63 ∨ v 47 ∨ ¬ v 7 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b43 : ¬ v 43 := u3x0 (d1830 v h) (neg2 b49) (neg2 b14)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b44 : ¬ v 44 := u3x0 (d1791 v h) (neg2 b7) (neg2 b46)
  have b70 : ¬ v 70 := u6x0 (d2732 v h) (neg2 b46) (neg2 b91) b31 (neg2 b49) b63
  have b61 : v 61 := u4x3 h.g6.c1180 b44 b47 b48
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  exact u4x4 h.g5.c975 b31 b63 b34 b35

theorem d2860 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 12 ∨ ¬ v 89 ∨ v 66 ∨ v 59 ∨ ¬ v 91 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b32 : ¬ v 32 := u3x1 (d1779 v h) (neg2 b7) (neg2 b30)
  have b75 : ¬ v 75 := u3x0 (d1712 v h) (neg2 b30) (neg2 b29)
  have b64 : v 64 := u5x0 (d2214 v h) (neg2 b12) (neg2 b29) (neg2 b30) (neg2 b91)
  have b68 : v 68 := u4x3 h.g5.c1009 b32 (neg2 b69) b34
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b52 : v 52 := u7x0 (d2089 v h) b63 (neg2 b49) (neg2 b46) (neg2 b91) (neg2 b89) b78
  have b6 : v 6 := u7x1 (d2301 v h) (neg2 b46) (neg2 b5) (neg2 b65) (neg2 b18) (neg2 b7) b59
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b51 : ¬ v 51 := u3x2 (d1796 v h) (neg2 b5) (neg2 b52)
  have b26 : v 26 := u4x1 h.g4.c881 b23 (neg2 b67) (neg2 b68)
  exact u9x9 (d1706 v h) (neg2 b52) b51 (neg2 b12) (neg2 b7) (neg2 b26) (neg2 b24) (neg2 b5) (neg2 b6) (neg2 b91)

theorem d2861 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 32 ∨ ¬ v 65 ∨ v 59 ∨ ¬ v 33 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b19 : ¬ v 19 := u4x1 h.g1.c310 (neg2 b18) (neg2 b32) (neg2 b33)
  exact u4x4 h.g4.c797 b16 b19 b59 (neg2 b65)

theorem d2862 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 66 ∨ ¬ v 33 ∨ ¬ v 49 ∨ v 31 ∨ v 63 ∨ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b92 : ¬ v 92 := u10x0 (d2858 v h) (neg2 b33) (neg2 b49) b31 b63 b47 (neg2 b7) (neg2 b5) b8 b48
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b14 : ¬ v 14 := u11x0 (d2859 v h) b71 b66 (neg2 b91) (neg2 b49) b31 b63 b47 (neg2 b7) b8 b48
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b69 : ¬ v 69 := u11x0 (d2860 v h) (neg2 b12) (neg2 b89) b66 b59 (neg2 b91) (neg2 b49) b63 (neg2 b7) (neg2 b5) b48
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b46 : ¬ v 46 := u6x1 (d2732 v h) (neg2 b70) (neg2 b91) b31 (neg2 b49) b63
  have b75 : v 75 := u5x2 (d2163 v h) b46 (neg2 b91) b48 b66
  have b68 : v 68 := u4x3 h.g6.c1216 b46 b66 b48
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b18 : ¬ v 18 := u6x0 (d2861 v h) (neg2 b32) (neg2 b65) b59 (neg2 b33) (neg2 b7)
  have b64 : ¬ v 64 := u4x2 h.g4.c809 b18 b66 (neg2 b65)
  have b6 : v 6 := u3x2 (d1857 v h) b14 b64
  have b56 : v 56 := u7x0 (d1705 v h) (neg2 b12) (neg2 b26) (neg2 b24) (neg2 b6) b64 b63
  have b52 : v 52 := u7x2 (d2480 v h) (neg2 b5) b64 (neg2 b75) b66 (neg2 b89) (neg2 b91)
  have b51 : ¬ v 51 := u4x2 h.g3.c578 (neg2 b44) (neg2 b49) (neg2 b56)
  exact u9x9 (d1706 v h) (neg2 b52) b51 (neg2 b12) (neg2 b7) (neg2 b26) (neg2 b24) (neg2 b5) (neg2 b6) (neg2 b91)

theorem d2863 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 88 ∨ v 66 ∨ ¬ v 91 ∨ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b77 : ¬ v 77 := u4x3 h.g6.c1154 b43 b47 b48
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b45 : ¬ v 45 := u4x2 h.g0.c117 (neg2 b5) (neg2 b7) (neg2 b46)
  exact u3x3 h.g7.c1410 (neg2 b88) (neg2 b76) b45

theorem d2864 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  exact u3x3 (d1712 v h) (neg2 b75) (neg2 b30) (neg2 b29)

theorem d2865 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ ¬ v 37 ∨ ¬ v 34 ∨ ¬ v 41 ∨ v 78 ∨ ¬ v 88 ∨ v 59 ∨ ¬ v 33 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b79 : ¬ v 79 := u3x1 h.g7.c1411 (neg2 b88) b52
  have b55 : v 55 := u5x2 (d1990 v h) b52 (neg2 b88) b63 b78
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b51 : ¬ v 51 := u4x2 h.g3.c556 (neg2 b37) (neg2 b41) (neg2 b55)
  have b54 : ¬ v 54 := u4x2 h.g3.c523 (neg2 b33) (neg2 b34) (neg2 b55)
  exact u4x4 h.g6.c1283 b51 b54 b59 (neg2 b80)

theorem d2866 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 88 ∨ v 66 ∨ v 59 ∨ ¬ v 91 ∨ ¬ v 33 ∨ v 31 ∨ v 63 ∨ ¬ v 62 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b5 : v 5 := u3x0 (d1841 v h) (neg2 b62) (neg2 b60)
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b7 : v 7 := u3x2 (d1850 v h) (neg2 b60) (neg2 b62)
  have b73 : ¬ v 73 := u5x0 (d2227 v h) (neg2 b88) (neg2 b5) (neg2 b7) (neg2 b91)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b46 : ¬ v 46 := u3x2 (d1791 v h) (neg2 b44) (neg2 b7)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b68 : v 68 := u4x3 h.g6.c1216 b46 b66 b48
  have b41 : v 41 := u6x0 (d2660 v h) (neg2 b74) b63 (neg2 b7) (neg2 b5) b66
  have b26 : v 26 := u4x1 h.g4.c881 b23 (neg2 b67) (neg2 b68)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b34 : v 34 := u4x2 h.g5.c974 b31 b63 (neg2 b71)
  have b40 : ¬ v 40 := u4x2 h.g2.c481 (neg2 b33) (neg2 b34) (neg2 b41)
  have b37 : v 37 := u4x0 h.g5.c1067 b40 b59 (neg2 b74)
  have b52 : v 52 := u9x0 (d2865 v h) (neg2 b37) (neg2 b34) (neg2 b41) b78 (neg2 b88) b59 (neg2 b33) b63
  have b54 : ¬ v 54 := u4x3 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b52)
  exact u7x7 (d2232 v h) (neg2 b60) b78 (neg2 b52) b54 (neg2 b88) b59 (neg2 b91)

theorem d2867 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 33 ∨ ¬ v 49 ∨ v 31 ∨ v 63 ∨ v 47 ∨ ¬ v 62 ∨ v 8 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b5 : v 5 := u3x0 (d1841 v h) (neg2 b62) (neg2 b60)
  have b7 : v 7 := u3x2 (d1850 v h) (neg2 b60) (neg2 b62)
  have b92 : ¬ v 92 := u10x0 (d2858 v h) (neg2 b33) (neg2 b49) b31 b63 b47 (neg2 b7) (neg2 b5) b8 b48
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u11x0 (d2862 v h) b66 (neg2 b33) (neg2 b49) b31 b63 b47 (neg2 b7) (neg2 b5) b8 b48
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b75 : ¬ v 75 := u11x0 (d2866 v h) (neg2 b88) b66 b59 (neg2 b91) (neg2 b33) b31 b63 (neg2 b62) b48 (neg2 b60)
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b45 : ¬ v 45 := u4x2 h.g0.c117 (neg2 b5) (neg2 b7) (neg2 b46)
  have b77 : ¬ v 77 := u4x3 h.g6.c1190 b45 b63 b48
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d2868 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 49 ∨ v 31 ∨ v 63 ∨ v 47 ∨ ¬ v 62 ∨ v 8 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b7 : v 7 := u3x2 (d1850 v h) (neg2 b60) (neg2 b62)
  have b5 : v 5 := u3x0 (d1841 v h) (neg2 b62) (neg2 b60)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b92 : ¬ v 92 := u10x0 (d2858 v h) (neg2 b33) (neg2 b49) b31 b63 b47 (neg2 b7) (neg2 b5) b8 b48
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b66 : v 66 := u10x0 (d2867 v h) (neg2 b33) (neg2 b49) b31 b63 b47 (neg2 b62) b8 b48 (neg2 b60)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b68 : ¬ v 68 := u4x3 h.g5.c899 b24 (neg2 b66) (neg2 b67)
  have b88 : ¬ v 88 := u3x0 h.g7.c1407 (neg2 b67) b24
  have b46 : v 46 := u4x0 h.g6.c1234 b47 b48 b68
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b70 : ¬ v 70 := u6x0 (d2732 v h) (neg2 b46) (neg2 b91) b31 (neg2 b49) b63
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d2869 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 40 ∨ ¬ v 42 ∨ ¬ v 79 ∨ ¬ v 44 ∨ v 61 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b51 : ¬ v 51 := u4x2 h.g3.c578 (neg2 b44) (neg2 b49) (neg2 b56)
  have b54 : ¬ v 54 := u4x2 h.g3.c566 (neg2 b40) (neg2 b42) (neg2 b56)
  exact u4x4 h.g7.c1285 b51 b54 (neg2 b79) b61

theorem d2870 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 44 ∨ ¬ v 92 ∨ ¬ v 89 ∨ v 66 ∨ ¬ v 49 ∨ v 31 ∨ v 63 ∨ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b80 : ¬ v 80 := u5x0 (d2157 v h) (neg2 b7) (neg2 b92) (neg2 b5) (neg2 b89)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b32 : ¬ v 32 := u3x1 (d1779 v h) (neg2 b7) (neg2 b30)
  have b72 : ¬ v 72 := u3x0 (d2150 v h) (neg2 b30) (neg2 b29)
  have b35 : ¬ v 35 := u4x1 h.g2.c494 (neg2 b30) (neg2 b44) (neg2 b49)
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b67 : v 67 := u4x2 h.g5.c1005 b32 (neg2 b69) b35
  have b64 : v 64 := u4x2 h.g5.c969 b31 b63 b35
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b26 : v 26 := u4x1 h.g4.c881 b23 (neg2 b67) (neg2 b68)
  have b19 : v 19 := u4x1 h.g4.c800 b16 (neg2 b64) (neg2 b65)
  have b12 : ¬ v 12 := u3x1 (d1817 v h) (neg2 b34) (neg2 b29)
  have b38 : ¬ v 38 := u8x0 (d2623 v h) (neg2 b26) (neg2 b24) (neg2 b92) b61 (neg2 b7) (neg2 b5) b72
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b74 : ¬ v 74 := u3x1 h.g7.c1417 (neg2 b89) b38
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b42 : v 42 := u4x3 h.g5.c1080 b38 b63 (neg2 b73)
  have b40 : v 40 := u9x2 (d2409 v h) (neg2 b42) b61 (neg2 b49) b47 (neg2 b14) (neg2 b19) (neg2 b18) (neg2 b92)
  have b56 : ¬ v 56 := u7x0 (d2869 v h) (neg2 b40) (neg2 b42) (neg2 b79) (neg2 b44) b61 (neg2 b49)
  have b52 : v 52 := u5x0 (d2004 v h) b56 (neg2 b89) b63 b78
  have b53 : v 53 := u5x0 (d2415 v h) b56 b78 b66 (neg2 b92)
  exact u4x4 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b52) (neg2 b53)

theorem d2871 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 89 ∨ v 66 ∨ v 33 ∨ ¬ v 49 ∨ v 31 ∨ v 63 ∨ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  have b69 : ¬ v 69 := u12x0 (d2870 v h) (neg2 b44) (neg2 b92) (neg2 b89) b66 (neg2 b49) b31 b63 b47 (neg2 b7) (neg2 b5) b8
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b30 : ¬ v 30 := u4x0 h.g2.c494 (neg2 b35) (neg2 b44) (neg2 b49)
  exact u4x4 h.g5.c961 b30 b33 (neg2 b70) b61

theorem d2872 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 78 ∨ ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 91 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b80 : ¬ v 80 := u3x1 h.g7.c1419 (neg2 b89) b52
  have b56 : v 56 := u5x1 (d2004 v h) b52 (neg2 b89) b63 b78
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b53 : ¬ v 53 := u4x2 h.g3.c522 (neg2 b32) (neg2 b35) (neg2 b56)
  exact u3x3 h.g8.c1436 (neg2 b91) (neg2 b79) b53

theorem d2873 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 66 ∨ v 33 ∨ ¬ v 49 ∨ v 31 ∨ v 63 ∨ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b92 : ¬ v 92 := u12x0 (d2871 v h) (neg2 b89) b66 b33 (neg2 b49) b31 b63 b47 (neg2 b7) (neg2 b5) b8 b48
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b14 : ¬ v 14 := u11x0 (d2859 v h) b71 b66 (neg2 b91) (neg2 b49) b31 b63 b47 (neg2 b7) b8 b48
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b69 : ¬ v 69 := u11x0 (d2860 v h) (neg2 b12) (neg2 b89) b66 b59 (neg2 b91) (neg2 b49) b63 (neg2 b7) (neg2 b5) b48
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b46 : ¬ v 46 := u6x1 (d2732 v h) (neg2 b70) (neg2 b91) b31 (neg2 b49) b63
  have b30 : ¬ v 30 := u3x2 (d1779 v h) (neg2 b7) (neg2 b32)
  have b75 : v 75 := u5x2 (d2163 v h) b46 (neg2 b91) b48 b66
  have b68 : v 68 := u4x3 h.g6.c1216 b46 b66 b48
  have b61 : v 61 := u7x1 (d2385 v h) b33 b92 b31 b30 (neg2 b7) (neg2 b5)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b6 : v 6 := u3x2 h.g7.c1414 (neg2 b89) (neg2 b61)
  have b52 : v 52 := u7x0 (d2872 v h) b78 (neg2 b32) (neg2 b35) (neg2 b91) (neg2 b89) b63
  have b51 : ¬ v 51 := u3x2 (d1796 v h) (neg2 b5) (neg2 b52)
  exact u9x9 (d1706 v h) (neg2 b52) b51 (neg2 b12) (neg2 b7) (neg2 b26) (neg2 b24) (neg2 b5) (neg2 b6) (neg2 b91)

theorem d2874 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 89 ∨ ¬ v 49 ∨ v 31 ∨ v 63 ∨ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b45 : ¬ v 45 := u6x0 (d2378 v h) b47 b61 (neg2 b92) (neg2 b7) (neg2 b5)
  have b65 : v 65 := u4x3 h.g6.c1189 b45 b63 b48
  have b77 : ¬ v 77 := u4x3 h.g6.c1190 b45 b63 b48
  exact u12x12 (d2857 v h) b89 b77 (neg2 b65) b45 (neg2 b92) (neg2 b49) b31 b87 b47 (neg2 b7) b8 b48

theorem d2875 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 12 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 31 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b35 : ¬ v 35 := u4x1 h.g2.c489 (neg2 b29) (neg2 b43) (neg2 b49)
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  exact u4x4 h.g5.c975 b31 b63 b34 b35

theorem d2876 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 29 ∨ ¬ v 30 ∨ ¬ v 18 ∨ v 73 ∨ v 59 ∨ ¬ v 91 ∨ v 66 ∨ v 47 ∨ ¬ v 7 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  have b19 : v 19 := u4x1 h.g4.c796 b16 b59 b61
  have b46 : ¬ v 46 := u3x2 (d1791 v h) (neg2 b44) (neg2 b7)
  have b75 : v 75 := u5x2 (d2163 v h) b46 (neg2 b91) b48 b66
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b39 : ¬ v 39 := u6x0 (d2297 v h) (neg2 b74) (neg2 b19) (neg2 b18) (neg2 b7) b59
  exact u9x9 (d2305 v h) (neg2 b74) b39 (neg2 b19) (neg2 b18) b29 b66 (neg2 b30) (neg2 b7) b59

theorem d2877 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 29 ∨ ¬ v 30 ∨ ¬ v 18 ∨ ¬ v 43 ∨ v 73 ∨ v 59 ∨ ¬ v 64 ∨ v 66 ∨ ¬ v 7 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b45 : ¬ v 45 := u2x0 (d2531 v h) (neg2 b75)
  have b65 : v 65 := u4x3 h.g6.c1198 b45 (neg2 b75) b48
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b39 : ¬ v 39 := u6x0 (d2297 v h) (neg2 b74) (neg2 b19) (neg2 b18) (neg2 b7) b59
  exact u9x9 (d2305 v h) (neg2 b74) b39 (neg2 b19) (neg2 b18) b29 b66 (neg2 b30) (neg2 b7) b59

theorem d2878 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 33 ∨ ¬ v 49 ∨ v 31 ∨ v 63 ∨ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b89 : ¬ v 89 := u11x0 (d2873 v h) b66 b33 (neg2 b49) b31 b63 b47 (neg2 b7) (neg2 b5) b8 b48
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b92 : ¬ v 92 := u10x0 (d2874 v h) b89 (neg2 b49) b31 b63 b47 (neg2 b7) (neg2 b5) b8 b48
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b73 : ¬ v 73 := u5x0 (d2227 v h) (neg2 b88) (neg2 b5) (neg2 b7) (neg2 b91)
  have b43 : v 43 := u8x0 (d2863 v h) (neg2 b88) b66 (neg2 b91) b47 (neg2 b7) (neg2 b5) b48
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b30 : v 30 := u4x0 (d2290 v h) b33 b70 b59
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b29 : ¬ v 29 := u6x0 (d2875 v h) (neg2 b12) (neg2 b43) (neg2 b49) b31 b63
  have b75 : ¬ v 75 := u11x0 (d2877 v h) b29 (neg2 b30) (neg2 b18) (neg2 b43) b73 b59 (neg2 b64) b66 (neg2 b7) b48
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b45 : ¬ v 45 := u4x2 h.g0.c117 (neg2 b5) (neg2 b7) (neg2 b46)
  have b77 : ¬ v 77 := u4x3 h.g6.c1190 b45 b63 b48
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d2879 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 24 ∨ ¬ v 49 ∨ v 31 ∨ v 63 ∨ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b89 : v 89 := u10x1 (d2874 v h) (neg2 b92) (neg2 b49) b31 b63 b47 (neg2 b7) (neg2 b5) b8 b48
  exact u3x3 h.g7.c1415 (neg2 b89) (neg2 b68) b24

theorem d2880 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 31 ∨ v 63 ∨ v 47 ∨ ¬ v 62 ∨ v 8 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b7 : v 7 := u3x2 (d1850 v h) (neg2 b60) (neg2 b62)
  have b5 : v 5 := u3x0 (d1841 v h) (neg2 b62) (neg2 b60)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b33 : ¬ v 33 := u9x0 (d2868 v h) (neg2 b49) b31 b63 b47 (neg2 b62) b8 b48 (neg2 b60)
  have b66 : v 66 := u10x0 (d2878 v h) b33 (neg2 b49) b31 b63 b47 (neg2 b7) (neg2 b5) b8 b48
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b92 : ¬ v 92 := u10x0 (d2879 v h) b24 (neg2 b49) b31 b63 b47 (neg2 b7) (neg2 b5) b8 b48
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b88 : ¬ v 88 := u3x0 h.g7.c1407 (neg2 b67) b24
  have b68 : ¬ v 68 := u4x3 h.g4.c890 b24 b63 (neg2 b67)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b46 : v 46 := u4x0 h.g6.c1234 b47 b48 b68
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b70 : ¬ v 70 := u6x0 (d2732 v h) (neg2 b46) (neg2 b91) b31 (neg2 b49) b63
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d2881 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 63 ∨ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b46 : v 46 := u4x0 h.g6.c1236 b47 b48 b49
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  exact u4x4 h.g0.c117 (neg2 b5) (neg2 b7) (neg2 b45) (neg2 b46)

theorem d2882 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 18 ∨ ¬ v 44 ∨ ¬ v 92 ∨ ¬ v 31 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b32 : ¬ v 32 := u4x3 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b33 : v 33 := u4x1 h.g5.c961 b30 (neg2 b70) b61
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b35 : v 35 := u4x3 h.g5.c999 b32 b66 (neg2 b70)
  have b89 : ¬ v 89 := u13x1 (d2854 v h) (neg2 b35) b66 (neg2 b18) (neg2 b44) (neg2 b92) (neg2 b33) (neg2 b49) b63 (neg2 b7) (neg2 b5) b8 b48
  have b88 : ¬ v 88 := u8x7 (d2284 v h) b8 (neg2 b92) (neg2 b35) b66 (neg2 b31) (neg2 b5) (neg2 b7)
  exact u3x3 h.g7.c1395 b87 b88 b89

theorem d2883 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 31 ∨ v 63 ∨ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : v 49 := u6x0 (d2881 v h) b63 b47 (neg2 b7) (neg2 b5) b48
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b45 : ¬ v 45 := u6x0 (d2378 v h) b47 b61 (neg2 b92) (neg2 b7) (neg2 b5)
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  have b65 : v 65 := u4x3 h.g6.c1189 b45 b63 b48
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b66 : v 66 := u11x0 (d2882 v h) (neg2 b18) (neg2 b44) (neg2 b92) (neg2 b31) (neg2 b49) b63 (neg2 b7) (neg2 b5) b8 b48
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b43 : ¬ v 43 := u3x1 (d2318 v h) (neg2 b66) (neg2 b44)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b89 : v 89 := u7x2 (d2412 v h) b48 b45 (neg2 b7) b43 b47 (neg2 b92)
  exact u3x3 h.g7.c1415 (neg2 b89) (neg2 b68) b24

theorem d2884 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 66 ∨ ¬ v 33 ∨ ¬ v 91 ∨ ¬ v 31 ∨ v 63 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b75 : v 75 := u5x2 (d2163 v h) b46 (neg2 b91) b48 b66
  have b68 : v 68 := u4x3 h.g6.c1216 b46 b66 b48
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  exact u4x4 h.g1.c391 (neg2 b24) (neg2 b26) (neg2 b31) (neg2 b33)

theorem d2885 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 31 ∨ v 63 ∨ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b92 : ¬ v 92 := u8x0 (d2883 v h) (neg2 b31) b63 b47 (neg2 b7) (neg2 b5) b8 b48
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  have b32 : ¬ v 32 := u4x3 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b33 : v 33 := u4x1 (d2290 v h) b30 b70 b59
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b34 : v 34 := u4x2 h.g5.c1001 b32 b66 (neg2 b71)
  have b46 : v 46 := u7x0 (d2884 v h) b66 (neg2 b33) (neg2 b91) (neg2 b31) b63 b48
  have b44 : ¬ v 44 := u3x0 (d1791 v h) (neg2 b7) (neg2 b46)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b6 : v 6 := u8x6 (d2296 v h) b44 b47 (neg2 b91) b75 (neg2 b5) (neg2 b7) b59
  have b61 : v 61 := u4x3 h.g6.c1180 b44 b47 b48
  have b12 : ¬ v 12 := u4x1 h.g0.c203 (neg2 b6) (neg2 b31) (neg2 b34)
  exact u3x3 (d1871 v h) (neg2 b61) b12 b8

theorem d2887 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 89 ∨ ¬ v 33 ∨ v 59 ∨ ¬ v 31 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b38 : v 38 := u3x2 h.g7.c1417 (neg2 b89) (neg2 b74)
  have b37 : ¬ v 37 := u3x0 (d1784 v h) (neg2 b38) (neg2 b5)
  have b40 : ¬ v 40 := u4x3 h.g2.c475 (neg2 b31) (neg2 b33) (neg2 b38)
  exact u4x4 h.g5.c1067 b37 b40 b59 (neg2 b74)

theorem d2888 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 74 ∨ ¬ v 12 ∨ v 68 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b73 : ¬ v 73 := u3x1 h.g8.c1434 (neg2 b91) b39
  have b72 : v 72 := u3x0 h.g8.c1446 b73 b74
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b41 : v 41 := u4x2 h.g6.c1117 b39 (neg2 b72) b68
  exact u3x3 (d1823 v h) (neg2 b41) (neg2 b12) (neg2 b36)

theorem d2889 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 47 ∨ ¬ v 62 ∨ v 8 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u3x2 (d1850 v h) (neg2 b60) (neg2 b62)
  have b5 : v 5 := u3x0 (d1841 v h) (neg2 b62) (neg2 b60)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b49 : v 49 := u6x0 (d2881 v h) b63 b47 (neg2 b7) (neg2 b5) b48
  have b31 : v 31 := u8x1 (d2880 v h) (neg2 b49) b63 b47 (neg2 b62) b8 b48 (neg2 b60)
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  have b32 : ¬ v 32 := u4x3 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31)
  have b92 : ¬ v 92 := u8x0 (d2883 v h) (neg2 b31) b63 b47 (neg2 b7) (neg2 b5) b8 b48
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b33 : v 33 := u4x1 (d2290 v h) b30 b70 b59
  have b66 : v 66 := u8x0 (d2885 v h) (neg2 b31) b63 b47 (neg2 b7) (neg2 b5) b8 b48
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b68 : ¬ v 68 := u4x3 h.g5.c899 b24 (neg2 b66) (neg2 b67)
  have b88 : ¬ v 88 := u3x0 h.g7.c1407 (neg2 b67) b24
  have b12 : v 12 := u3x1 (d1870 v h) b68 b8
  have b46 : v 46 := u4x0 h.g6.c1234 b47 b48 b68
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b74 : ¬ v 74 := u6x0 (d2887 v h) (neg2 b89) (neg2 b33) b59 (neg2 b31) (neg2 b5)
  have b39 : v 39 := u5x0 (d2888 v h) b74 (neg2 b12) b68 (neg2 b91)
  have b37 : ¬ v 37 := u3x0 (d1785 v h) (neg2 b39) (neg2 b7)
  have b38 : ¬ v 38 := u4x2 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b39)
  have b42 : ¬ v 42 := u4x1 h.g3.c543 (neg2 b39) (neg2 b46) (neg2 b49)
  have b72 : ¬ v 72 := u2x0 (d1882 v h) b37
  have b73 : ¬ v 73 := u4x2 h.g5.c1080 b38 b63 b42
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d2890 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 18 ∨ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b45 : ¬ v 45 := u6x0 (d2378 v h) b47 b61 (neg2 b92) (neg2 b7) (neg2 b5)
  exact u4x4 h.g6.c1207 b45 b47 b48 b65

theorem d2891 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 62 ∨ v 8 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x2 (d1850 v h) (neg2 b60) (neg2 b62)
  have b5 : v 5 := u3x0 (d1841 v h) (neg2 b62) (neg2 b60)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b63 : v 63 := u6x0 (d2889 v h) b47 (neg2 b62) b8 b48 (neg2 b60)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b92 : ¬ v 92 := u7x0 (d2890 v h) b18 b47 (neg2 b7) (neg2 b5) b8 b48
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b64 : ¬ v 64 := u3x1 h.g8.c1432 (neg2 b91) b18
  have b45 : ¬ v 45 := u4x2 h.g0.c117 (neg2 b5) (neg2 b7) (neg2 b46)
  have b44 : ¬ v 44 := u3x0 (d1791 v h) (neg2 b7) (neg2 b46)
  have b65 : v 65 := u4x3 h.g6.c1201 b45 b47 b64
  have b61 : v 61 := u4x3 h.g6.c1180 b44 b47 b48
  have b20 : v 20 := u4x2 h.g4.c821 b18 (neg2 b63) (neg2 b65)
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  exact u3x3 (d1805 v h) (neg2 b20) (neg2 b12) (neg2 b15)

theorem d2892 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 16 ∨ ¬ v 89 ∨ v 31 ∨ v 61 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 47 ∨ ¬ v 5 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b69 : v 69 := u5x3 (d1998 v h) b31 (neg2 b89) b35 b63
  have b64 : v 64 := u4x2 h.g5.c969 b31 b63 b35
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b75 : ¬ v 75 := u2x1 (d2864 v h) (neg2 b69)
  have b19 : v 19 := u4x1 h.g4.c800 b16 (neg2 b64) (neg2 b65)
  have b59 : v 59 := u9x3 (d2160 v h) (neg2 b92) b61 (neg2 b19) b48 (neg2 b47) (neg2 b5) (neg2 b89) (neg2 b29)
  exact u7x7 (d2156 v h) (neg2 b59) b75 b48 (neg2 b47) (neg2 b5) (neg2 b89) (neg2 b29)

theorem d2893 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 89 ∨ v 61 ∨ ¬ v 92 ∨ ¬ v 49 ∨ ¬ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b75 : ¬ v 75 := u2x1 (d2864 v h) (neg2 b69)
  have b59 : ¬ v 59 := u7x0 (d2156 v h) b75 b48 (neg2 b47) (neg2 b5) (neg2 b89) (neg2 b29)
  have b19 : ¬ v 19 := u10x4 (d2158 v h) (neg2 b7) (neg2 b49) (neg2 b92) b61 b59 (neg2 b47) (neg2 b5) (neg2 b89) (neg2 b29)
  exact u4x4 h.g4.c797 b16 b19 b59 (neg2 b65)

theorem d2894 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 73 ∨ ¬ v 26 ∨ v 69 ∨ ¬ v 89 ∨ v 66 ∨ v 31 ∨ v 61 ∨ ¬ v 92 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b38 : ¬ v 38 := u8x0 (d2623 v h) (neg2 b26) (neg2 b24) (neg2 b92) b61 (neg2 b7) (neg2 b5) b72
  have b42 : ¬ v 42 := u14x3 (d2594 v h) b31 (neg2 b73) b48 (neg2 b49) (neg2 b92) b69 b66 b72 (neg2 b89) b61 b63 (neg2 b7) (neg2 b5)
  exact u4x4 h.g5.c1080 b38 b63 (neg2 b73) b42

theorem d2896 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 73 ∨ ¬ v 26 ∨ ¬ v 89 ∨ v 61 ∨ ¬ v 92 ∨ ¬ v 7 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b38 : ¬ v 38 := u8x0 (d2623 v h) (neg2 b26) (neg2 b24) (neg2 b92) b61 (neg2 b7) (neg2 b5) b72
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  exact u3x3 h.g7.c1417 (neg2 b89) (neg2 b74) b38

theorem d2897 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 59 ∨ ¬ v 30 ∨ ¬ v 35 ∨ v 61 ∨ ¬ v 49 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b54 : ¬ v 54 := u4x2 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b56)
  have b51 : ¬ v 51 := u4x2 h.g2.c515 (neg2 b30) (neg2 b35) (neg2 b56)
  exact u4x4 h.g6.c1282 b51 b54 b59 b61

theorem d2898 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 26 ∨ v 48 ∨ v 69 ∨ ¬ v 89 ∨ v 66 ∨ v 31 ∨ v 61 ∨ ¬ v 92 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b73 : ¬ v 73 := u14x1 (d2894 v h) b72 (neg2 b26) b69 (neg2 b89) b66 b31 b61 (neg2 b92) (neg2 b49) b63 (neg2 b7) (neg2 b5) b48
  exact u8x8 (d2896 v h) b72 b73 (neg2 b26) (neg2 b89) b61 (neg2 b92) (neg2 b7) (neg2 b5)

theorem d2900 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 89 ∨ v 66 ∨ v 31 ∨ v 61 ∨ ¬ v 92 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b35 : v 35 := u10x0 (d2892 v h) b16 (neg2 b89) b31 b61 (neg2 b92) b63 (neg2 b47) (neg2 b5) b48
  have b33 : ¬ v 33 := u4x0 h.g2.c503 (neg2 b35) (neg2 b47) (neg2 b49)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b69 : ¬ v 69 := u9x0 (d2893 v h) (neg2 b89) b61 (neg2 b92) (neg2 b49) (neg2 b47) (neg2 b7) (neg2 b5) b48
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b30 : v 30 := u4x0 h.g5.c961 b33 (neg2 b70) b61
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b40 : v 40 := u10x0 (d2398 v h) (neg2 b89) (neg2 b30) (neg2 b35) (neg2 b5) b66 b72 (neg2 b92) (neg2 b7) b61
  have b26 : ¬ v 26 := u13x1 (d2898 v h) b72 b48 b69 (neg2 b89) b66 b31 b61 (neg2 b92) (neg2 b49) b63 (neg2 b7) (neg2 b5)
  have b42 : ¬ v 42 := u4x1 h.g3.c545 (neg2 b40) (neg2 b47) (neg2 b49)
  have b67 : ¬ v 67 := u4x2 h.g4.c881 b23 b26 (neg2 b68)
  have b39 : v 39 := u5x0 (d2396 v h) b42 b66 b72 (neg2 b92)
  have b19 : ¬ v 19 := u7x5 (d1548 v h) (neg2 b40) b67 (neg2 b47) b66 (neg2 b49) (neg2 b18)
  have b38 : ¬ v 38 := u4x2 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b39)
  have b64 : ¬ v 64 := u4x2 h.g4.c800 b16 b19 (neg2 b65)
  exact u4x4 h.g5.c1077 b38 b63 b64 b42

theorem d2901 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 79 ∨ ¬ v 30 ∨ ¬ v 35 ∨ v 61 ∨ ¬ v 49 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b54 : ¬ v 54 := u4x2 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b56)
  have b51 : ¬ v 51 := u4x2 h.g2.c515 (neg2 b30) (neg2 b35) (neg2 b56)
  exact u4x4 h.g7.c1285 b51 b54 (neg2 b79) b61

theorem d2902 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 66 ∨ v 31 ∨ v 61 ∨ ¬ v 92 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b80 : ¬ v 80 := u5x0 (d2157 v h) (neg2 b7) (neg2 b92) (neg2 b5) (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b35 : v 35 := u10x0 (d2892 v h) b16 (neg2 b89) b31 b61 (neg2 b92) b63 (neg2 b47) (neg2 b5) b48
  have b33 : ¬ v 33 := u4x0 h.g2.c503 (neg2 b35) (neg2 b47) (neg2 b49)
  have b69 : ¬ v 69 := u9x0 (d2893 v h) (neg2 b89) b61 (neg2 b92) (neg2 b49) (neg2 b47) (neg2 b7) (neg2 b5) b48
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b30 : v 30 := u4x0 h.g5.c961 b33 (neg2 b70) b61
  have b72 : v 72 := u12x0 (d2900 v h) (neg2 b89) b66 b31 b61 (neg2 b92) (neg2 b49) b63 (neg2 b47) (neg2 b7) (neg2 b5) b48
  have b78 : ¬ v 78 := u2x0 (d1616 v h) (neg2 b72)
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b56 : ¬ v 56 := u7x0 (d2901 v h) (neg2 b79) (neg2 b30) (neg2 b35) b61 (neg2 b49) (neg2 b47)
  have b52 : v 52 := u5x0 (d2004 v h) b56 (neg2 b89) b63 b78
  have b53 : v 53 := u5x0 (d2415 v h) b56 b78 b66 (neg2 b92)
  exact u4x4 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b52) (neg2 b53)

theorem d2903 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 75 ∨ ¬ v 88 ∨ v 63 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b77 : ¬ v 77 := u4x3 h.g6.c1190 b45 b63 b48
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d2904 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 45 ∨ v 61 ∨ ¬ v 68 ∨ v 63 ∨ ¬ v 5 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  exact u6x6 (d2129 v h) (neg2 b5) (neg2 b24) b48 (neg2 b67) (neg2 b45) b61

theorem d2905 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 88 ∨ v 66 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b75 : ¬ v 75 := u2x1 (d2864 v h) (neg2 b69)
  have b32 : ¬ v 32 := u3x1 (d1779 v h) (neg2 b7) (neg2 b30)
  have b45 : v 45 := u5x0 (d2903 v h) b75 (neg2 b88) b63 b48
  have b67 : ¬ v 67 := u7x0 (d2904 v h) (neg2 b45) b61 (neg2 b68) b63 (neg2 b5) b48
  have b14 : v 14 := u3x1 (d1866 v h) b67 b8
  have b35 : v 35 := u4x3 h.g5.c996 b32 b66 b67
  exact u3x3 (d1818 v h) (neg2 b14) (neg2 b35) (neg2 b29)

theorem d2906 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 31 ∨ ¬ v 92 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u11x0 (d2902 v h) b66 b31 b61 (neg2 b92) (neg2 b49) b63 (neg2 b47) (neg2 b7) (neg2 b5) b48
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b69 : ¬ v 69 := u9x0 (d2905 v h) (neg2 b88) b66 (neg2 b92) b63 (neg2 b7) (neg2 b5) b8 b48
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b34 : v 34 := u4x2 h.g5.c974 b31 b63 (neg2 b71)
  have b30 : ¬ v 30 := u3x2 (d1779 v h) (neg2 b7) (neg2 b32)
  have b33 : ¬ v 33 := u5x1 (d2372 v h) (neg2 b47) (neg2 b34) (neg2 b32) b66
  have b59 : v 59 := u4x2 h.g5.c958 b30 b33 b61
  have b6 : v 6 := u6x4 (d1903 v h) b30 b70 b61 b31 b33
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b43 : ¬ v 43 := u3x0 (d1830 v h) (neg2 b49) (neg2 b14)
  have b45 : ¬ v 45 := u4x2 h.g1.c246 (neg2 b6) (neg2 b14) (neg2 b49)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  exact u5x5 (d2903 v h) b45 b75 (neg2 b88) b63 b48

theorem d2907 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 92 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b66 : v 66 := u10x0 (d2906 v h) b31 (neg2 b92) (neg2 b49) b63 (neg2 b47) (neg2 b7) (neg2 b5) b8 b48
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b67 : ¬ v 67 := u4x2 h.g5.c899 b24 (neg2 b66) (neg2 b68)
  have b27 : v 27 := u4x2 h.g5.c902 b24 (neg2 b66) (neg2 b68)
  have b89 : ¬ v 89 := u3x0 h.g7.c1415 (neg2 b68) b24
  have b14 : v 14 := u3x1 (d1866 v h) b67 b8
  have b12 : ¬ v 12 := u3x2 (d1811 v h) (neg2 b27) (neg2 b22)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b43 : ¬ v 43 := u3x0 (d1830 v h) (neg2 b49) (neg2 b14)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b45 : v 45 := u5x0 (d2903 v h) b75 (neg2 b88) b63 b48
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b34 : v 34 := u4x2 h.g5.c974 b31 b63 (neg2 b71)
  have b6 : ¬ v 6 := u4x0 h.g1.c246 (neg2 b14) (neg2 b45) (neg2 b49)
  have b30 : ¬ v 30 := u3x2 (d1779 v h) (neg2 b7) (neg2 b32)
  have b65 : v 65 := u3x1 (d1861 v h) b12 b6
  have b33 : v 33 := u6x5 (d1903 v h) b30 b70 b61 b31 b6
  exact u6x6 (d2376 v h) (neg2 b65) (neg2 b7) (neg2 b92) (neg2 b33) (neg2 b34) (neg2 b32)

theorem d2908 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b31 : v 31 := u9x0 (d2907 v h) (neg2 b92) (neg2 b49) b63 (neg2 b47) (neg2 b7) (neg2 b5) b8 b48
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  have b32 : ¬ v 32 := u4x3 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b33 : v 33 := u4x1 h.g5.c961 b30 (neg2 b70) b61
  have b45 : ¬ v 45 := u4x2 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b47)
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b66 : v 66 := u4x1 h.g5.c999 b32 (neg2 b70) b35
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b67 : ¬ v 67 := u4x2 h.g5.c899 b24 (neg2 b66) (neg2 b68)
  have b89 : ¬ v 89 := u3x0 h.g7.c1415 (neg2 b68) b24
  have b14 : v 14 := u3x1 (d1866 v h) b67 b8
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b43 : ¬ v 43 := u3x0 (d1830 v h) (neg2 b49) (neg2 b14)
  have b75 : v 75 := u5x1 (d2903 v h) b45 (neg2 b88) b63 b48
  exact u2x2 (d1877 v h) (neg2 b75) b43

theorem d2909 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 61 ∨ v 66 ∨ ¬ v 65 ∨ ¬ v 91 ∨ v 63 ∨ ¬ v 47 ∨ ¬ v 7 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b75 : ¬ v 75 := u2x1 (d2864 v h) (neg2 b69)
  have b32 : ¬ v 32 := u3x1 (d1779 v h) (neg2 b7) (neg2 b30)
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b64 : v 64 := u6x0 (d1709 v h) (neg2 b91) b32 b63 (neg2 b69) (neg2 b29)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b19 : v 19 := u6x0 (d2148 v h) (neg2 b30) (neg2 b64) b61 (neg2 b65) (neg2 b29)
  exact u4x4 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b46) (neg2 b47)

theorem d2910 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 66 ∨ ¬ v 89 ∨ v 31 ∨ v 59 ∨ ¬ v 91 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 47 ∨ ¬ v 7 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b69 : ¬ v 69 := u9x0 (d2909 v h) b61 b66 (neg2 b65) (neg2 b91) b63 (neg2 b47) (neg2 b7) b48
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b33 : ¬ v 33 := u4x0 h.g2.c503 (neg2 b35) (neg2 b47) (neg2 b49)
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  exact u3x3 (d1779 v h) (neg2 b7) (neg2 b32) (neg2 b30)

theorem d2911 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 89 ∨ v 31 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b92 : ¬ v 92 := u8x0 (d2908 v h) (neg2 b49) b63 (neg2 b47) (neg2 b7) (neg2 b5) b8 b48
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b61 : v 61 := u11x0 (d2910 v h) b66 (neg2 b89) b31 b59 (neg2 b91) (neg2 b49) b63 (neg2 b47) (neg2 b7) b48
  have b6 : v 6 := u3x2 h.g7.c1414 (neg2 b89) (neg2 b61)
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b69 : ¬ v 69 := u11x0 (d2860 v h) (neg2 b12) (neg2 b89) b66 b59 (neg2 b91) (neg2 b49) b63 (neg2 b7) (neg2 b5) b48
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b46 : ¬ v 46 := u6x1 (d2732 v h) (neg2 b70) (neg2 b91) b31 (neg2 b49) b63
  have b75 : v 75 := u5x2 (d2163 v h) b46 (neg2 b91) b48 b66
  have b68 : v 68 := u4x3 h.g6.c1216 b46 b66 b48
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b52 : v 52 := u7x0 (d2872 v h) b78 (neg2 b32) (neg2 b35) (neg2 b91) (neg2 b89) b63
  have b51 : ¬ v 51 := u3x2 (d1796 v h) (neg2 b5) (neg2 b52)
  exact u9x9 (d1706 v h) (neg2 b52) b51 (neg2 b12) (neg2 b7) (neg2 b26) (neg2 b24) (neg2 b5) (neg2 b6) (neg2 b91)

theorem d2912 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 45 ∨ ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 49 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b54 : ¬ v 54 := u4x3 h.g3.c580 (neg2 b45) (neg2 b47) (neg2 b52)
  have b56 : ¬ v 56 := u4x3 h.g3.c582 (neg2 b45) (neg2 b49) (neg2 b52)
  have b50 : ¬ v 50 := u3x2 (d1832 v h) (neg2 b52) (neg2 b6)
  have b55 : ¬ v 55 := u4x3 h.g1.c266 (neg2 b6) (neg2 b12) (neg2 b52)
  exact u4x4 h.g6.c1263 b50 b54 b55 b56

theorem d2913 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 31 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b92 : ¬ v 92 := u8x0 (d2908 v h) (neg2 b49) b63 (neg2 b47) (neg2 b7) (neg2 b5) b8 b48
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b66 : v 66 := u10x0 (d2911 v h) (neg2 b89) b31 (neg2 b49) b63 (neg2 b47) (neg2 b7) (neg2 b5) b8 b48
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b68 : ¬ v 68 := u4x3 h.g5.c899 b24 (neg2 b66) (neg2 b67)
  have b28 : v 28 := u4x3 h.g4.c891 b24 b63 (neg2 b67)
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b12 : v 12 := u3x1 (d1870 v h) b68 b8
  have b44 : ¬ v 44 := u4x2 h.g2.c431 (neg2 b23) (neg2 b28) (neg2 b49)
  have b30 : ¬ v 30 := u4x2 h.g1.c389 (neg2 b23) (neg2 b28) (neg2 b35)
  have b33 : ¬ v 33 := u4x0 h.g2.c503 (neg2 b35) (neg2 b47) (neg2 b49)
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b46 : ¬ v 46 := u6x1 (d2732 v h) (neg2 b70) (neg2 b91) b31 (neg2 b49) b63
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b61 : v 61 := u4x3 h.g5.c958 b30 b33 b59
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b6 : v 6 := u3x2 h.g7.c1414 (neg2 b89) (neg2 b61)
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b45 : v 45 := u4x0 h.g6.c1190 b63 b48 (neg2 b77)
  have b52 : ¬ v 52 := u6x0 (d2912 v h) (neg2 b45) (neg2 b6) (neg2 b12) (neg2 b49) (neg2 b47)
  have b78 : v 78 := u7x1 (d2872 v h) b52 (neg2 b32) (neg2 b35) (neg2 b91) (neg2 b89) b63
  have b50 : v 50 := u2x1 (d1878 v h) (neg2 b78)
  have b51 : v 51 := u2x1 (d1884 v h) (neg2 b78)
  exact u3x3 (d2269 v h) (neg2 b66) (neg2 b50) (neg2 b51)

theorem d2914 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 75 ∨ v 48 ∨ ¬ v 18 ∨ ¬ v 43 ∨ v 73 ∨ v 59 ∨ ¬ v 64 ∨ v 66 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b29 : v 29 := u11x1 (d2877 v h) (neg2 b75) (neg2 b30) (neg2 b18) (neg2 b43) b73 b59 (neg2 b64) b66 (neg2 b7) b48
  exact u3x3 (d1712 v h) (neg2 b75) (neg2 b30) (neg2 b29)

theorem d2916 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 88 ∨ ¬ v 91 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b66 : ¬ v 66 := u2x0 (d1880 v h) b23
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b45 : v 45 := u5x0 (d2903 v h) b75 (neg2 b88) b63 b48
  exact u4x4 h.g0.c117 (neg2 b5) (neg2 b7) (neg2 b45) (neg2 b46)

theorem d2917 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 62 ∨ v 8 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b5 : v 5 := u3x0 (d1841 v h) (neg2 b62) (neg2 b60)
  have b7 : v 7 := u3x2 (d1850 v h) (neg2 b60) (neg2 b62)
  have b47 : v 47 := u5x0 (d2891 v h) (neg2 b62) b8 b48 (neg2 b60)
  have b92 : ¬ v 92 := u8x0 (d2908 v h) (neg2 b49) b63 (neg2 b47) (neg2 b7) (neg2 b5) b8 b48
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u9x0 (d2913 v h) b31 (neg2 b49) b63 (neg2 b47) (neg2 b7) (neg2 b5) b8 b48
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b73 : ¬ v 73 := u5x0 (d2227 v h) (neg2 b88) (neg2 b5) (neg2 b7) (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b66 : ¬ v 66 := u2x0 (d1880 v h) b23
  have b75 : v 75 := u7x0 (d2916 v h) (neg2 b88) (neg2 b91) b63 (neg2 b7) (neg2 b5) b48
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b33 : ¬ v 33 := u11x5 (d2866 v h) (neg2 b75) (neg2 b88) b66 b59 (neg2 b91) b31 b63 (neg2 b62) b48 (neg2 b60)
  have b30 : ¬ v 30 := u10x0 (d2914 v h) (neg2 b75) b48 (neg2 b18) (neg2 b43) b73 b59 (neg2 b64) b66 (neg2 b7)
  exact u4x4 (d2290 v h) b30 b33 b70 b59

theorem d2918 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 46 ∨ v 74 ∨ ¬ v 31 ∨ ¬ v 91 ∨ v 63 ∨ ¬ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : ¬ v 24 := u5x1 (d2638 v h) (neg2 b31) b59 (neg2 b5) b61
  have b68 : ¬ v 68 := u4x3 h.g4.c890 b24 b63 (neg2 b67)
  have b12 : v 12 := u3x1 (d1870 v h) b68 b8
  have b39 : v 39 := u5x0 (d2888 v h) b74 (neg2 b12) b68 (neg2 b91)
  have b37 : ¬ v 37 := u3x0 (d1785 v h) (neg2 b39) (neg2 b7)
  have b40 : ¬ v 40 := u4x1 h.g3.c541 (neg2 b39) (neg2 b46) (neg2 b47)
  exact u4x4 h.g5.c1066 b37 b40 b59 b61

theorem d2919 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 89 ∨ ¬ v 31 ∨ ¬ v 91 ∨ v 63 ∨ ¬ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  have b32 : ¬ v 32 := u4x3 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b33 : v 33 := u4x1 (d2290 v h) b30 b70 b59
  have b74 : ¬ v 74 := u6x0 (d2887 v h) (neg2 b89) (neg2 b33) b59 (neg2 b31) (neg2 b5)
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b34 : v 34 := u4x2 h.g5.c1001 b32 b66 (neg2 b71)
  have b46 : v 46 := u7x0 (d2884 v h) b66 (neg2 b33) (neg2 b91) (neg2 b31) b63 b48
  have b61 : v 61 := u10x0 (d2918 v h) (neg2 b46) b74 (neg2 b31) (neg2 b91) b63 (neg2 b47) (neg2 b7) (neg2 b5) b8
  have b6 : v 6 := u3x2 h.g7.c1414 (neg2 b89) (neg2 b61)
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  exact u4x4 h.g0.c203 (neg2 b6) (neg2 b12) (neg2 b31) (neg2 b34)

theorem d2920 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 31 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b92 : ¬ v 92 := u8x0 (d2908 v h) (neg2 b49) b63 (neg2 b47) (neg2 b7) (neg2 b5) b8 b48
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  have b32 : ¬ v 32 := u4x3 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b33 : v 33 := u4x1 (d2290 v h) b30 b70 b59
  have b45 : ¬ v 45 := u4x2 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b47)
  have b77 : ¬ v 77 := u4x3 h.g6.c1190 b45 b63 b48
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b74 : ¬ v 74 := u6x0 (d2887 v h) (neg2 b89) (neg2 b33) b59 (neg2 b31) (neg2 b5)
  have b66 : v 66 := u10x0 (d2919 v h) (neg2 b89) (neg2 b31) (neg2 b91) b63 (neg2 b47) (neg2 b7) (neg2 b5) b8 b48
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b68 : ¬ v 68 := u4x3 h.g5.c899 b24 (neg2 b66) (neg2 b67)
  have b28 : v 28 := u4x3 h.g4.c891 b24 b63 (neg2 b67)
  have b12 : v 12 := u3x1 (d1870 v h) b68 b8
  have b44 : ¬ v 44 := u4x2 h.g2.c431 (neg2 b23) (neg2 b28) (neg2 b49)
  have b39 : v 39 := u5x0 (d2888 v h) b74 (neg2 b12) b68 (neg2 b91)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b37 : ¬ v 37 := u3x0 (d1785 v h) (neg2 b39) (neg2 b7)
  have b38 : ¬ v 38 := u4x2 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b39)
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b72 : ¬ v 72 := u2x0 (d1882 v h) b37
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b42 : ¬ v 42 := u4x1 h.g3.c543 (neg2 b39) (neg2 b46) (neg2 b49)
  exact u4x4 h.g5.c1080 b38 b63 (neg2 b73) b42

theorem d2921 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 63 ∨ ¬ v 62 ∨ v 8 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b47 : v 47 := u5x0 (d2891 v h) (neg2 b62) b8 b48 (neg2 b60)
  have b7 : v 7 := u3x2 (d1850 v h) (neg2 b60) (neg2 b62)
  have b5 : v 5 := u3x0 (d1841 v h) (neg2 b62) (neg2 b60)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b92 : ¬ v 92 := u8x0 (d2908 v h) (neg2 b49) b63 (neg2 b47) (neg2 b7) (neg2 b5) b8 b48
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b31 : v 31 := u7x0 (d2917 v h) (neg2 b49) b63 (neg2 b62) b8 b48 (neg2 b60)
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  have b32 : ¬ v 32 := u4x3 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b33 : v 33 := u4x1 (d2290 v h) b30 b70 b59
  have b89 : ¬ v 89 := u9x0 (d2920 v h) (neg2 b31) (neg2 b49) b63 (neg2 b47) (neg2 b7) (neg2 b5) b8 b48
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b75 : v 75 := u7x0 (d2916 v h) (neg2 b88) (neg2 b91) b63 (neg2 b7) (neg2 b5) b48
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b66 : ¬ v 66 := u2x0 (d1880 v h) b23
  have b46 : ¬ v 46 := u3x2 (d1791 v h) (neg2 b44) (neg2 b7)
  exact u7x7 (d2884 v h) b46 b66 (neg2 b33) (neg2 b91) (neg2 b31) b63 b48

theorem d2922 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 33 ∨ v 61 ∨ ¬ v 32 ∨ v 59 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b37 : ¬ v 37 := u3x0 (d1785 v h) (neg2 b39) (neg2 b7)
  have b40 : ¬ v 40 := u4x3 h.g2.c478 (neg2 b32) (neg2 b33) (neg2 b39)
  exact u4x4 h.g5.c1066 b37 b40 b59 b61

theorem d2924 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 64 ∨ v 31 ∨ ¬ v 91 ∨ ¬ v 89 ∨ v 69 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b38 : ¬ v 38 := u4x2 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b39)
  have b42 : ¬ v 42 := u7x1 (d2663 v h) b31 (neg2 b39) (neg2 b91) (neg2 b89) b63 b69
  exact u4x4 h.g5.c1077 b38 b63 b64 b42

theorem d2925 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 59 ∨ ¬ v 89 ∨ ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b38 : v 38 := u3x2 h.g7.c1417 (neg2 b89) (neg2 b74)
  have b37 : ¬ v 37 := u3x0 (d1784 v h) (neg2 b38) (neg2 b5)
  have b40 : ¬ v 40 := u4x1 h.g3.c538 (neg2 b38) (neg2 b45) (neg2 b47)
  exact u4x4 h.g5.c1067 b37 b40 b59 (neg2 b74)

theorem d2926 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 69 ∨ v 24 ∨ ¬ v 45 ∨ v 63 ∨ ¬ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b92 : ¬ v 92 := u2x0 h.g8.c1437 b68
  have b59 : ¬ v 59 := u3x0 (d1867 v h) b68 b8
  have b12 : v 12 := u3x1 (d1870 v h) b68 b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b74 : ¬ v 74 := u6x0 (d2925 v h) b59 (neg2 b89) (neg2 b45) (neg2 b47) (neg2 b5)
  have b39 : v 39 := u5x0 (d2888 v h) b74 (neg2 b12) b68 (neg2 b91)
  have b37 : ¬ v 37 := u3x0 (d1785 v h) (neg2 b39) (neg2 b7)
  have b38 : ¬ v 38 := u4x2 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b39)
  have b72 : ¬ v 72 := u2x0 (d1882 v h) b37
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b42 : v 42 := u4x3 h.g5.c1080 b38 b63 (neg2 b73)
  have b31 : v 31 := u7x0 (d2663 v h) (neg2 b42) (neg2 b39) (neg2 b91) (neg2 b89) b63 b69
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  have b32 : ¬ v 32 := u4x3 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31)
  have b33 : ¬ v 33 := u4x1 h.g2.c496 (neg2 b31) (neg2 b45) (neg2 b47)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  exact u4x4 (d2290 v h) b30 b33 b70 b59

theorem d2928 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 61 ∨ ¬ v 88 ∨ ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b38 : v 38 := u3x2 h.g7.c1409 (neg2 b88) (neg2 b73)
  have b37 : ¬ v 37 := u3x0 (d1784 v h) (neg2 b38) (neg2 b5)
  have b40 : ¬ v 40 := u4x1 h.g3.c538 (neg2 b38) (neg2 b45) (neg2 b47)
  exact u4x4 h.g5.c1069 b37 b40 (neg2 b73) b61

theorem d2929 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 73 ∨ ¬ v 92 ∨ ¬ v 14 ∨ v 67 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b72 : v 72 := u3x0 h.g8.c1446 b73 b74
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b42 : v 42 := u4x3 h.g6.c1113 b39 (neg2 b72) b67
  exact u3x3 (d1824 v h) (neg2 b36) (neg2 b42) (neg2 b14)

theorem d2930 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 62 ∨ v 8 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u5x0 (d2891 v h) (neg2 b62) b8 b48 (neg2 b60)
  have b7 : v 7 := u3x2 (d1850 v h) (neg2 b60) (neg2 b62)
  have b5 : v 5 := u3x0 (d1841 v h) (neg2 b62) (neg2 b60)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b49 : ¬ v 49 := u6x0 (d2921 v h) b63 (neg2 b62) b8 b48 (neg2 b60)
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b66 : v 66 := u6x5 (d2608 v h) b48 b49 b63 (neg2 b7) (neg2 b5)
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b89 : ¬ v 89 := u9x0 (d2926 v h) b69 b24 (neg2 b45) b63 (neg2 b47) (neg2 b7) (neg2 b5) b8
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b67 : ¬ v 67 := u3x1 h.g7.c1407 (neg2 b88) b24
  have b91 : ¬ v 91 := u7x2 (d2916 v h) b75 (neg2 b88) b63 (neg2 b7) (neg2 b5) b48
  have b14 : v 14 := u3x1 (d1866 v h) b67 b8
  have b61 : ¬ v 61 := u3x1 (d1865 v h) b67 b8
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b73 : ¬ v 73 := u6x0 (d2928 v h) b61 (neg2 b88) (neg2 b45) (neg2 b47) (neg2 b5)
  have b39 : v 39 := u5x0 (d2929 v h) b73 (neg2 b92) (neg2 b14) b67
  have b37 : ¬ v 37 := u3x0 (d1785 v h) (neg2 b39) (neg2 b7)
  have b38 : ¬ v 38 := u4x2 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b39)
  have b72 : ¬ v 72 := u2x0 (d1882 v h) b37
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b41 : v 41 := u4x2 h.g5.c1082 b38 b63 (neg2 b74)
  have b32 : ¬ v 32 := u8x0 (d2280 v h) (neg2 b41) (neg2 b39) (neg2 b5) (neg2 b7) (neg2 b88) b69 b63
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  have b33 : ¬ v 33 := u4x1 h.g2.c496 (neg2 b31) (neg2 b45) (neg2 b47)
  exact u4x4 h.g5.c961 b30 b33 (neg2 b70) b61

theorem d2932 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 35 ∨ ¬ v 92 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b70 : ¬ v 70 := u4x2 h.g5.c999 b32 b66 b35
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d2935 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 92 ∨ v 31 ∨ ¬ v 63 ∨ ¬ v 7 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b64 : v 64 := u4x2 h.g5.c985 b31 b33 b65
  have b70 : ¬ v 70 := u4x2 h.g5.c988 b31 b33 b65
  have b21 : v 21 := u4x3 h.g4.c819 b18 (neg2 b63) (neg2 b64)
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b14 : ¬ v 14 := u3x1 (d1806 v h) (neg2 b21) (neg2 b15)
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b59 : ¬ v 59 := u3x0 (d1869 v h) b14 b8
  have b30 : ¬ v 30 := u3x2 (d1779 v h) (neg2 b7) (neg2 b32)
  exact u4x4 h.g5.c958 b30 b33 b59 b61

theorem d2936 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 32 ∨ ¬ v 33 ∨ v 61 ∨ ¬ v 92 ∨ ¬ v 49 ∨ v 72 ∨ v 66 ∨ ¬ v 16 ∨ ¬ v 47 ∨ ¬ v 7 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b39 : ¬ v 39 := u6x0 (d2922 v h) (neg2 b33) b61 (neg2 b32) b59 (neg2 b7)
  have b42 : v 42 := u5x1 (d2396 v h) b39 b66 b72 (neg2 b92)
  have b40 : ¬ v 40 := u4x0 h.g3.c545 (neg2 b42) (neg2 b47) (neg2 b49)
  have b21 : ¬ v 21 := u6x1 (d2426 v h) (neg2 b42) (neg2 b16) b61 b59 (neg2 b49)
  have b64 : v 64 := u6x1 (d2322 v h) b40 b65 (neg2 b5) b61 b59
  exact u4x4 h.g4.c810 b18 b66 (neg2 b64) b21

theorem d2937 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 6 ∨ ¬ v 14 ∨ v 65 ∨ ¬ v 92 ∨ ¬ v 49 ∨ v 72 ∨ v 66 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b42 : v 42 := u5x1 (d2396 v h) b39 b66 b72 (neg2 b92)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b40 : ¬ v 40 := u4x0 h.g3.c545 (neg2 b42) (neg2 b47) (neg2 b49)
  have b38 : ¬ v 38 := u4x2 h.g0.c225 (neg2 b6) (neg2 b14) (neg2 b42)
  exact u4x4 h.g6.c1096 b38 b40 (neg2 b73) b65

theorem d2938 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 31 ∨ ¬ v 49 ∨ ¬ v 63 ∨ ¬ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b33 : v 33 := u6x0 (d2935 v h) (neg2 b92) b31 (neg2 b63) (neg2 b7) b8
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b32 : v 32 := u4x0 (d2932 v h) b35 (neg2 b92) (neg2 b63)
  have b59 : v 59 := u12x0 (d2936 v h) (neg2 b32) (neg2 b33) b61 (neg2 b92) (neg2 b49) b72 b66 (neg2 b16) (neg2 b47) (neg2 b7) (neg2 b5)
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b6 : v 6 := u3x2 (d1858 v h) b65 (neg2 b59)
  have b21 : ¬ v 21 := u3x0 (d1806 v h) (neg2 b14) (neg2 b15)
  have b64 : ¬ v 64 := u4x2 h.g4.c810 b18 b66 b21
  have b39 : v 39 := u9x0 (d2937 v h) (neg2 b6) (neg2 b14) b65 (neg2 b92) (neg2 b49) b72 b66 (neg2 b47)
  have b38 : ¬ v 38 := u4x2 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b39)
  have b40 : ¬ v 40 := u4x3 h.g2.c478 (neg2 b32) (neg2 b33) (neg2 b39)
  exact u4x4 h.g6.c1093 b38 b40 b64 b65

theorem d2939 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 34 ∨ ¬ v 33 ∨ v 64 ∨ v 59 ∨ ¬ v 91 ∨ v 72 ∨ v 66 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b73 : ¬ v 73 := u3x1 h.g8.c1434 (neg2 b91) b39
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b41 : v 41 := u4x2 h.g6.c1109 b39 b66 (neg2 b74)
  have b40 : ¬ v 40 := u4x2 h.g2.c481 (neg2 b33) (neg2 b34) (neg2 b41)
  have b37 : v 37 := u4x0 h.g5.c1067 b40 b59 (neg2 b74)
  have b38 : v 38 := u4x0 h.g6.c1094 b40 b64 (neg2 b74)
  exact u3x3 (d1784 v h) (neg2 b37) (neg2 b38) (neg2 b5)

theorem d2940 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 64 ∨ ¬ v 46 ∨ ¬ v 49 ∨ ¬ v 47 ∨ ¬ v 7 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b38 : ¬ v 38 := u4x2 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b39)
  have b42 : ¬ v 42 := u4x1 h.g3.c543 (neg2 b39) (neg2 b46) (neg2 b49)
  have b40 : ¬ v 40 := u4x1 h.g3.c541 (neg2 b39) (neg2 b46) (neg2 b47)
  exact u4x4 h.g6.c1095 b38 b40 b64 b42

theorem d2941 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 39 ∨ v 64 ∨ ¬ v 46 ∨ v 59 ∨ ¬ v 91 ∨ ¬ v 49 ∨ v 72 ∨ v 66 ∨ ¬ v 47 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b32 : ¬ v 32 := u4x0 h.g2.c499 (neg2 b33) (neg2 b46) (neg2 b47)
  have b34 : ¬ v 34 := u9x1 (d2939 v h) b39 (neg2 b33) b64 b59 (neg2 b91) b72 b66 (neg2 b5)
  exact u4x4 h.g5.c1002 b32 b66 b34 b35

theorem d2942 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 49 ∨ ¬ v 63 ∨ ¬ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b92 : ¬ v 92 := u8x0 (d2938 v h) b31 (neg2 b49) (neg2 b63) (neg2 b47) (neg2 b7) (neg2 b5) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b64 : ¬ v 64 := u3x1 h.g8.c1432 (neg2 b91) b18
  have b39 : ¬ v 39 := u7x0 (d2940 v h) b64 (neg2 b46) (neg2 b49) (neg2 b47) (neg2 b7) (neg2 b5)
  have b33 : ¬ v 33 := u11x0 (d2941 v h) b39 b64 (neg2 b46) b59 (neg2 b91) (neg2 b49) b72 b66 (neg2 b47) (neg2 b5)
  have b71 : ¬ v 71 := u4x3 h.g5.c986 b31 b33 b64
  have b35 : v 35 := u4x3 h.g5.c987 b31 b33 b64
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b32 : ¬ v 32 := u4x0 h.g2.c501 (neg2 b35) (neg2 b46) (neg2 b49)
  exact u3x3 h.g8.c1433 (neg2 b91) (neg2 b70) b32

theorem d2943 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 32 ∨ v 30 ∨ ¬ v 49 ∨ ¬ v 63 ∨ ¬ v 47 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b35 : v 35 := u4x1 (d2932 v h) b32 (neg2 b92) (neg2 b63)
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b33 : ¬ v 33 := u4x0 h.g2.c503 (neg2 b35) (neg2 b47) (neg2 b49)
  exact u4x4 h.g5.c961 b30 b33 (neg2 b70) b61

theorem d2944 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 63 ∨ ¬ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b31 : v 31 := u8x0 (d2942 v h) (neg2 b49) (neg2 b63) (neg2 b47) (neg2 b7) (neg2 b5) b8 b48
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  have b32 : ¬ v 32 := u4x3 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31)
  have b92 : ¬ v 92 := u7x0 (d2943 v h) b32 b30 (neg2 b49) (neg2 b63) (neg2 b47) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b64 : ¬ v 64 := u3x1 h.g8.c1432 (neg2 b91) b18
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b39 : ¬ v 39 := u7x0 (d2940 v h) b64 (neg2 b46) (neg2 b49) (neg2 b47) (neg2 b7) (neg2 b5)
  have b33 : v 33 := u4x1 (d2290 v h) b30 b70 b59
  exact u11x11 (d2941 v h) (neg2 b33) b39 b64 (neg2 b46) b59 (neg2 b91) (neg2 b49) b72 b66 (neg2 b47) (neg2 b5)

theorem d2945 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 35 ∨ ¬ v 33 ∨ v 65 ∨ v 61 ∨ ¬ v 92 ∨ v 72 ∨ v 66 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b42 : v 42 := u5x1 (d2396 v h) b39 b66 b72 (neg2 b92)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b40 : ¬ v 40 := u4x2 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b42)
  have b37 : v 37 := u4x0 h.g5.c1069 b40 (neg2 b73) b61
  have b38 : v 38 := u4x0 h.g6.c1096 b40 (neg2 b73) b65
  exact u3x3 (d1784 v h) (neg2 b37) (neg2 b38) (neg2 b5)

theorem d2946 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 92 ∨ ¬ v 46 ∨ ¬ v 63 ∨ ¬ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b37 : ¬ v 37 := u3x0 (d1785 v h) (neg2 b39) (neg2 b7)
  have b38 : ¬ v 38 := u4x2 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b39)
  have b40 : ¬ v 40 := u4x1 h.g3.c541 (neg2 b39) (neg2 b46) (neg2 b47)
  have b64 : v 64 := u4x2 h.g6.c1093 b38 b40 b65
  have b59 : v 59 := u4x2 h.g5.c1066 b37 b40 b61
  have b21 : v 21 := u4x3 h.g4.c819 b18 (neg2 b63) (neg2 b64)
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  exact u3x3 (d1806 v h) (neg2 b21) (neg2 b14) (neg2 b15)

theorem d2947 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 39 ∨ v 65 ∨ v 61 ∨ ¬ v 92 ∨ ¬ v 46 ∨ ¬ v 63 ∨ ¬ v 47 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b32 : ¬ v 32 := u4x0 h.g2.c499 (neg2 b33) (neg2 b46) (neg2 b47)
  have b35 : ¬ v 35 := u9x1 (d2945 v h) b39 (neg2 b33) b65 b61 (neg2 b92) b72 b66 (neg2 b5)
  exact u4x4 (d2932 v h) b32 b35 (neg2 b92) (neg2 b63)

theorem d2948 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 46 ∨ ¬ v 63 ∨ ¬ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b39 : ¬ v 39 := u8x0 (d2946 v h) (neg2 b92) (neg2 b46) (neg2 b63) (neg2 b47) (neg2 b7) (neg2 b5) b8
  have b33 : ¬ v 33 := u9x0 (d2947 v h) b39 b65 b61 (neg2 b92) (neg2 b46) (neg2 b63) (neg2 b47) (neg2 b5)
  have b31 : v 31 := u6x2 (d2935 v h) b33 (neg2 b92) (neg2 b63) (neg2 b7) b8
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  have b32 : ¬ v 32 := u4x3 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31)
  have b70 : ¬ v 70 := u4x2 h.g5.c961 b30 b33 b61
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d2949 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 46 ∨ ¬ v 63 ∨ ¬ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b92 : ¬ v 92 := u7x0 (d2948 v h) (neg2 b46) (neg2 b63) (neg2 b47) (neg2 b7) (neg2 b5) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b64 : ¬ v 64 := u3x1 h.g8.c1432 (neg2 b91) b18
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b37 : ¬ v 37 := u3x0 (d1785 v h) (neg2 b39) (neg2 b7)
  have b38 : ¬ v 38 := u4x2 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b39)
  have b40 : ¬ v 40 := u4x1 h.g3.c541 (neg2 b39) (neg2 b46) (neg2 b47)
  have b65 : v 65 := u4x3 h.g6.c1093 b38 b40 b64
  have b61 : v 61 := u4x3 h.g5.c1066 b37 b40 b59
  have b20 : v 20 := u4x2 h.g4.c821 b18 (neg2 b63) (neg2 b65)
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  exact u3x3 (d1805 v h) (neg2 b20) (neg2 b12) (neg2 b15)

theorem d2950 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 39 ∨ v 64 ∨ v 59 ∨ ¬ v 91 ∨ ¬ v 46 ∨ v 72 ∨ v 69 ∨ v 66 ∨ ¬ v 47 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b32 : ¬ v 32 := u4x0 h.g2.c499 (neg2 b33) (neg2 b46) (neg2 b47)
  have b34 : ¬ v 34 := u9x1 (d2939 v h) b39 (neg2 b33) b64 b59 (neg2 b91) b72 b66 (neg2 b5)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b71 : ¬ v 71 := u4x3 h.g5.c1001 b32 b66 b34
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d2951 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 33 ∨ v 64 ∨ v 59 ∨ v 69 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b30 : v 30 := u4x0 (d2290 v h) b33 b70 b59
  have b31 : v 31 := u4x0 h.g5.c986 b33 b64 (neg2 b71)
  exact u3x3 (d1778 v h) (neg2 b31) (neg2 b5) (neg2 b30)

theorem d2952 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 8 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b5 : v 5 := u3x0 (d1841 v h) (neg2 b62) (neg2 b60)
  have b7 : v 7 := u3x2 (d1850 v h) (neg2 b60) (neg2 b62)
  have b47 : v 47 := u5x0 (d2891 v h) (neg2 b62) b8 b48 (neg2 b60)
  have b63 : v 63 := u5x0 (d2930 v h) (neg2 b62) b8 b48 (neg2 b60)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b49 : ¬ v 49 := u7x0 (d2944 v h) (neg2 b63) (neg2 b47) (neg2 b7) (neg2 b5) b8 b48
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b92 : ¬ v 92 := u7x0 (d2948 v h) (neg2 b46) (neg2 b63) (neg2 b47) (neg2 b7) (neg2 b5) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b64 : ¬ v 64 := u3x1 h.g8.c1432 (neg2 b91) b18
  have b39 : ¬ v 39 := u7x0 (d2949 v h) (neg2 b46) (neg2 b63) (neg2 b47) (neg2 b7) (neg2 b5) b8
  have b33 : ¬ v 33 := u11x0 (d2950 v h) b39 b64 b59 (neg2 b91) (neg2 b46) b72 b69 b66 (neg2 b47) (neg2 b5)
  have b70 : v 70 := u6x0 (d2951 v h) b33 b64 b59 b69 (neg2 b5)
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b31 : ¬ v 31 := u4x2 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b32)
  have b30 : ¬ v 30 := u3x2 (d1779 v h) (neg2 b7) (neg2 b32)
  have b65 : v 65 := u4x3 h.g5.c985 b31 b33 b64
  have b61 : v 61 := u7x1 (d2385 v h) b33 b92 b31 b30 (neg2 b7) (neg2 b5)
  have b20 : v 20 := u4x2 h.g4.c821 b18 (neg2 b63) (neg2 b65)
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  exact u3x3 (d1805 v h) (neg2 b20) (neg2 b12) (neg2 b15)

theorem d2953 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 43 ∨ v 47 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : v 49 := u6x0 (d2881 v h) b63 b47 (neg2 b7) (neg2 b5) b48
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b31 : ¬ v 31 := u8x1 (d2883 v h) (neg2 b92) b63 b47 (neg2 b7) (neg2 b5) b8 b48
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  have b33 : ¬ v 33 := u10x1 (d2858 v h) (neg2 b92) (neg2 b49) b31 b63 b47 (neg2 b7) (neg2 b5) b8 b48
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  exact u10x10 (d2878 v h) b66 b33 (neg2 b49) b31 b63 b47 (neg2 b7) (neg2 b5) b8 b48

theorem d2954 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 33 ∨ v 47 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ v 8 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b62 : ¬ v 62 := u4x0 (d2952 v h) b8 b48 (neg2 b60)
  have b43 : v 43 := u4x0 h.g6.c1153 b47 b48 b62
  have b92 : ¬ v 92 := u8x0 (d2953 v h) (neg2 b43) b47 (neg2 b5) b63 (neg2 b7) b8 b48
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b49 : v 49 := u6x0 (d2881 v h) b63 b47 (neg2 b7) (neg2 b5) b48
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b59 : ¬ v 59 := u3x0 (d1869 v h) b14 b8
  have b67 : v 67 := u3x0 (d1866 v h) b14 b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b31 : ¬ v 31 := u8x1 (d2885 v h) b66 b63 b47 (neg2 b7) (neg2 b5) b8 b48
  have b29 : ¬ v 29 := u6x0 (d2875 v h) (neg2 b12) (neg2 b43) (neg2 b49) b31 b63
  have b89 : ¬ v 89 := u11x0 (d2862 v h) b66 (neg2 b33) (neg2 b49) b31 b63 b47 (neg2 b7) (neg2 b5) b8 b48
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b75 : v 75 := u7x0 (d2916 v h) (neg2 b88) (neg2 b91) b63 (neg2 b7) (neg2 b5) b48
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b73 : ¬ v 73 := u5x0 (d2227 v h) (neg2 b88) (neg2 b5) (neg2 b7) (neg2 b91)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b46 : ¬ v 46 := u3x2 (d1791 v h) (neg2 b44) (neg2 b7)
  have b34 : v 34 := u4x2 h.g5.c974 b31 b63 (neg2 b71)
  have b41 : v 41 := u6x0 (d2660 v h) (neg2 b74) b63 (neg2 b7) (neg2 b5) b66
  have b68 : v 68 := u4x3 h.g6.c1216 b46 b66 b48
  have b40 : ¬ v 40 := u4x2 h.g2.c481 (neg2 b33) (neg2 b34) (neg2 b41)
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  have b37 : v 37 := u4x0 h.g5.c1067 b40 b59 (neg2 b74)
  have b52 : v 52 := u9x0 (d2865 v h) (neg2 b37) (neg2 b34) (neg2 b41) b78 (neg2 b88) b59 (neg2 b33) b63
  have b54 : ¬ v 54 := u4x3 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b52)
  exact u7x7 (d2232 v h) (neg2 b60) b78 (neg2 b52) b54 (neg2 b88) b59 (neg2 b91)

theorem d2955 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 12 ∨ ¬ v 49 ∨ ¬ v 43 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b28 : ¬ v 28 := u4x1 h.g2.c426 (neg2 b22) (neg2 b43) (neg2 b49)
  have b27 : ¬ v 27 := u3x0 (d1811 v h) (neg2 b22) (neg2 b12)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  exact u4x4 h.g5.c903 b24 (neg2 b66) b27 b28

theorem d2956 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ v 8 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : ¬ v 62 := u4x0 (d2952 v h) b8 b48 (neg2 b60)
  have b43 : v 43 := u4x0 h.g6.c1153 b47 b48 b62
  have b49 : v 49 := u6x0 (d2881 v h) b63 b47 (neg2 b7) (neg2 b5) b48
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b66 : ¬ v 66 := u5x0 (d2955 v h) (neg2 b12) (neg2 b49) (neg2 b43) (neg2 b5)
  have b31 : ¬ v 31 := u8x1 (d2885 v h) b66 b63 b47 (neg2 b7) (neg2 b5) b8 b48
  have b33 : v 33 := u10x1 (d2878 v h) b66 (neg2 b49) b31 b63 b47 (neg2 b7) (neg2 b5) b8 b48
  exact u9x9 (d2954 v h) b66 (neg2 b33) b47 (neg2 b5) b63 (neg2 b7) b8 b48 (neg2 b60)

theorem d2957 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 34 ∨ v 66 ∨ v 59 ∨ ¬ v 91 ∨ ¬ v 33 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b75 : v 75 := u7x0 (d2916 v h) (neg2 b88) (neg2 b91) b63 (neg2 b7) (neg2 b5) b48
  have b73 : ¬ v 73 := u5x0 (d2227 v h) (neg2 b88) (neg2 b5) (neg2 b7) (neg2 b91)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b46 : ¬ v 46 := u3x2 (d1791 v h) (neg2 b44) (neg2 b7)
  have b41 : v 41 := u6x0 (d2660 v h) (neg2 b74) b63 (neg2 b7) (neg2 b5) b66
  have b68 : v 68 := u4x3 h.g6.c1216 b46 b66 b48
  have b40 : ¬ v 40 := u4x2 h.g2.c481 (neg2 b33) (neg2 b34) (neg2 b41)
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  have b37 : v 37 := u4x0 h.g5.c1067 b40 b59 (neg2 b74)
  have b52 : v 52 := u9x0 (d2865 v h) (neg2 b37) (neg2 b34) (neg2 b41) b78 (neg2 b88) b59 (neg2 b33) b63
  have b54 : ¬ v 54 := u4x3 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b52)
  exact u7x7 (d2232 v h) (neg2 b60) b78 (neg2 b52) b54 (neg2 b88) b59 (neg2 b91)

theorem d2958 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 49 ∨ v 48 ∨ v 63 ∨ ¬ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b31 : ¬ v 31 := u9x1 (d2920 v h) (neg2 b89) (neg2 b49) b63 (neg2 b47) (neg2 b7) (neg2 b5) b8 b48
  exact u9x9 (d2913 v h) (neg2 b89) b31 (neg2 b49) b63 (neg2 b47) (neg2 b7) (neg2 b5) b8 b48

theorem d2959 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 33 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ v 8 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b47 : v 47 := u7x0 (d2956 v h) (neg2 b5) b63 (neg2 b7) b8 b48 (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b92 : ¬ v 92 := u8x0 (d2908 v h) (neg2 b49) b63 (neg2 b47) (neg2 b7) (neg2 b5) b8 b48
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b89 : ¬ v 89 := u8x0 (d2958 v h) (neg2 b49) b48 b63 (neg2 b47) (neg2 b7) (neg2 b5) b8
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b75 : v 75 := u7x0 (d2916 v h) (neg2 b88) (neg2 b91) b63 (neg2 b7) (neg2 b5) b48
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b45 : ¬ v 45 := u2x0 (d2531 v h) (neg2 b75)
  have b65 : v 65 := u4x3 h.g6.c1198 b45 (neg2 b75) b48
  have b32 : ¬ v 32 := u6x1 (d2861 v h) (neg2 b18) (neg2 b65) b59 (neg2 b33) (neg2 b7)
  have b66 : ¬ v 66 := u2x0 (d1880 v h) b23
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  exact u11x11 (d2957 v h) (neg2 b88) (neg2 b34) b66 b59 (neg2 b91) (neg2 b33) (neg2 b5) b63 (neg2 b7) b48 (neg2 b60)

theorem d2960 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ v 8 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : v 47 := u7x0 (d2956 v h) (neg2 b5) b63 (neg2 b7) b8 b48 (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b49 : ¬ v 49 := u8x0 (d2959 v h) (neg2 b33) (neg2 b5) b63 (neg2 b7) b8 b48 (neg2 b60)
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b66 : v 66 := u6x5 (d2608 v h) b48 b49 b63 (neg2 b7) (neg2 b5)
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b89 : ¬ v 89 := u9x0 (d2926 v h) b69 b24 (neg2 b45) b63 (neg2 b47) (neg2 b7) (neg2 b5) b8
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b67 : ¬ v 67 := u3x1 h.g7.c1407 (neg2 b88) b24
  have b91 : ¬ v 91 := u7x2 (d2916 v h) b75 (neg2 b88) b63 (neg2 b7) (neg2 b5) b48
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b14 : v 14 := u3x1 (d1866 v h) b67 b8
  have b61 : ¬ v 61 := u3x1 (d1865 v h) b67 b8
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b73 : ¬ v 73 := u6x0 (d2928 v h) b61 (neg2 b88) (neg2 b45) (neg2 b47) (neg2 b5)
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b34 : v 34 := u4x2 h.g5.c974 b31 b63 (neg2 b71)
  have b39 : v 39 := u5x0 (d2929 v h) b73 (neg2 b92) (neg2 b14) b67
  have b65 : ¬ v 65 := u6x0 (d2376 v h) (neg2 b7) (neg2 b92) (neg2 b33) (neg2 b34) (neg2 b32)
  have b38 : ¬ v 38 := u4x2 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b39)
  have b41 : ¬ v 41 := u8x1 (d2280 v h) (neg2 b32) (neg2 b39) (neg2 b5) (neg2 b7) (neg2 b88) b69 b63
  have b40 : ¬ v 40 := u4x3 h.g2.c478 (neg2 b32) (neg2 b33) (neg2 b39)
  exact u4x4 h.g6.c1099 b38 b40 b41 b65

theorem d2961 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 33 ∨ ¬ v 47 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ v 62 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b92 : ¬ v 92 := u8x0 (d2908 v h) (neg2 b49) b63 (neg2 b47) (neg2 b7) (neg2 b5) b8 b48
  have b89 : ¬ v 89 := u8x0 (d2958 v h) (neg2 b49) b48 b63 (neg2 b47) (neg2 b7) (neg2 b5) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b75 : v 75 := u7x0 (d2916 v h) (neg2 b88) (neg2 b91) b63 (neg2 b7) (neg2 b5) b48
  have b73 : ¬ v 73 := u5x0 (d2227 v h) (neg2 b88) (neg2 b5) (neg2 b7) (neg2 b91)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b30 : ¬ v 30 := u10x0 (d2914 v h) (neg2 b75) b48 (neg2 b18) (neg2 b43) b73 b59 (neg2 b64) b66 (neg2 b7)
  have b70 : v 70 := u4x2 (d2290 v h) b30 b33 b59
  have b35 : v 35 := u4x3 h.g5.c960 b30 b33 b59
  have b29 : v 29 := u4x0 h.g5.c934 b33 (neg2 b70) b62
  exact u4x4 h.g2.c489 (neg2 b29) (neg2 b35) (neg2 b43) (neg2 b49)

theorem d2962 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ v 8 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b62 : ¬ v 62 := u4x0 (d2952 v h) b8 b48 (neg2 b60)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b47 : v 47 := u7x0 (d2956 v h) (neg2 b5) b63 (neg2 b7) b8 b48 (neg2 b60)
  have b33 : ¬ v 33 := u7x0 (d2960 v h) (neg2 b5) b63 (neg2 b7) b8 b48 (neg2 b60)
  have b49 : ¬ v 49 := u9x0 (d2961 v h) b33 (neg2 b47) (neg2 b5) b63 (neg2 b7) b62 b8 b48
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b66 : v 66 := u6x5 (d2608 v h) b48 b49 b63 (neg2 b7) (neg2 b5)
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b70 : ¬ v 70 := u4x2 h.g5.c934 b29 b33 b62
  have b89 : ¬ v 89 := u9x0 (d2926 v h) b69 b24 (neg2 b45) b63 (neg2 b47) (neg2 b7) (neg2 b5) b8
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b91 : ¬ v 91 := u7x2 (d2916 v h) b75 (neg2 b88) b63 (neg2 b7) (neg2 b5) b48
  have b67 : ¬ v 67 := u3x1 h.g7.c1407 (neg2 b88) b24
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b14 : v 14 := u3x1 (d1866 v h) b67 b8
  have b61 : ¬ v 61 := u3x1 (d1865 v h) b67 b8
  have b32 : v 32 := u4x0 h.g5.c1013 b33 b67 (neg2 b71)
  have b73 : ¬ v 73 := u6x0 (d2928 v h) b61 (neg2 b88) (neg2 b45) (neg2 b47) (neg2 b5)
  have b39 : v 39 := u5x0 (d2929 v h) b73 (neg2 b92) (neg2 b14) b67
  have b37 : ¬ v 37 := u3x0 (d1785 v h) (neg2 b39) (neg2 b7)
  have b38 : ¬ v 38 := u4x2 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b39)
  have b41 : ¬ v 41 := u8x1 (d2280 v h) (neg2 b32) (neg2 b39) (neg2 b5) (neg2 b7) (neg2 b88) b69 b63
  have b72 : ¬ v 72 := u2x0 (d1882 v h) b37
  have b74 : ¬ v 74 := u4x3 h.g5.c1082 b38 b63 b41
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d2963 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 47 ∨ ¬ v 13 ∨ ¬ v 7 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b46 : ¬ v 46 := u4x2 h.g0.c123 (neg2 b7) (neg2 b13) (neg2 b49)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b77 : ¬ v 77 := u4x3 h.g6.c1181 b44 b47 b48
  have b61 : v 61 := u4x3 h.g6.c1180 b44 b47 b48
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b92 : ¬ v 92 := u3x0 h.g8.c1439 (neg2 b61) b8
  have b91 : ¬ v 91 := u3x0 h.g8.c1435 (neg2 b76) b46
  exact u3x3 h.g7.c1420 b90 b91 b92

theorem d2964 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 13 ∨ v 48 ∨ ¬ v 7 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b49 : ¬ v 49 := u6x0 (d2963 v h) b47 (neg2 b13) (neg2 b7) b8 b48
  have b46 : v 46 := u4x0 h.g6.c1236 b47 b48 b49
  have b44 : v 44 := u4x0 h.g6.c1182 b47 b48 b49
  exact u3x3 (d1791 v h) (neg2 b44) (neg2 b7) (neg2 b46)

theorem d2965 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 66 ∨ v 35 ∨ ¬ v 49 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 63 ∨ ¬ v 7 ∨ v 62 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b46 : ¬ v 46 := u4x2 h.g0.c123 (neg2 b7) (neg2 b13) (neg2 b49)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b91 : ¬ v 91 := u5x1 (d2163 v h) b46 b75 b48 b66
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b47 : v 47 := u5x0 (d2964 v h) (neg2 b13) b48 (neg2 b7) b8
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b70 : ¬ v 70 := u4x2 h.g5.c999 b32 b66 b35
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b72 : ¬ v 72 := u3x0 (d2150 v h) (neg2 b30) (neg2 b29)
  have b12 : ¬ v 12 := u3x1 (d1817 v h) (neg2 b34) (neg2 b29)
  have b64 : v 64 := u4x2 h.g5.c969 b31 b63 b35
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b19 : v 19 := u4x1 h.g4.c800 b16 (neg2 b64) (neg2 b65)
  have b79 : ¬ v 79 := u7x0 (d2159 v h) b62 (neg2 b49) (neg2 b18) (neg2 b19) (neg2 b47) (neg2 b29)
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b53 : v 53 := u3x2 h.g8.c1444 (neg2 b92) (neg2 b80)
  have b54 : ¬ v 54 := u4x3 h.g1.c373 (neg2 b18) (neg2 b19) (neg2 b53)
  have b55 : v 55 := u4x2 h.g6.c1261 b50 b54 b62
  have b36 : v 36 := u12x0 (d2138 v h) (neg2 b53) (neg2 b55) (neg2 b13) b61 b62 (neg2 b19) b46 (neg2 b18) (neg2 b92) b48 b66
  have b39 : ¬ v 39 := u7x0 (d1620 v h) (neg2 b7) (neg2 b55) (neg2 b19) b61 (neg2 b53) (neg2 b18)
  have b42 : ¬ v 42 := u3x1 (d1824 v h) (neg2 b36) (neg2 b14)
  exact u5x5 (d2396 v h) b39 b42 b66 b72 (neg2 b92)

theorem d2966 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 26 ∨ v 64 ∨ ¬ v 14 ∨ v 61 ∨ ¬ v 24 ∨ ¬ v 92 ∨ v 66 ∨ v 46 ∨ ¬ v 13 ∨ v 63 ∨ v 62 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b68 : v 68 := u4x3 h.g6.c1216 b46 b66 b48
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b36 : v 36 := u9x0 (d1647 v h) b48 b46 b74 b39 (neg2 b13) b62 b61 b66
  have b42 : ¬ v 42 := u3x1 (d1824 v h) (neg2 b36) (neg2 b14)
  have b67 : v 67 := u4x2 h.g6.c1104 b39 b66 b42
  have b38 : v 38 := u4x0 h.g5.c1077 b63 b64 b42
  have b22 : v 22 := u4x0 h.g4.c854 b26 (neg2 b67) (neg2 b68)
  exact u4x4 h.g2.c401 (neg2 b22) (neg2 b24) (neg2 b36) (neg2 b38)

theorem d2967 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 33 ∨ ¬ v 49 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 63 ∨ ¬ v 7 ∨ v 62 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b47 : v 47 := u5x0 (d2964 v h) (neg2 b13) b48 (neg2 b7) b8
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b46 : ¬ v 46 := u4x2 h.g0.c123 (neg2 b7) (neg2 b13) (neg2 b49)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : ¬ v 91 := u5x1 (d2163 v h) b46 b75 b48 b66
  have b68 : v 68 := u4x3 h.g6.c1216 b46 b66 b48
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b32 : v 32 := u11x0 (d2965 v h) b66 b35 (neg2 b49) (neg2 b65) (neg2 b13) b63 (neg2 b7) b62 b8 b48
  have b34 : ¬ v 34 := u5x2 (d2372 v h) (neg2 b47) (neg2 b33) (neg2 b32) b66
  have b59 : v 59 := u6x3 (d2861 v h) (neg2 b18) (neg2 b32) (neg2 b65) (neg2 b33) (neg2 b7)
  have b19 : ¬ v 19 := u4x1 h.g1.c310 (neg2 b18) (neg2 b32) (neg2 b33)
  have b31 : v 31 := u4x0 h.g5.c975 b63 b34 b35
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b64 : ¬ v 64 := u4x2 h.g4.c800 b16 b19 (neg2 b65)
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b39 : v 39 := u13x0 (d2966 v h) b26 b64 (neg2 b14) b61 (neg2 b24) (neg2 b92) b66 b46 (neg2 b13) b63 b62 b48
  have b38 : ¬ v 38 := u4x2 h.g2.c474 (neg2 b31) (neg2 b32) (neg2 b39)
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b7) (neg2 b13) (neg2 b39)
  exact u4x4 h.g5.c1077 b38 b63 b64 b42

theorem d2968 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 14 ∨ ¬ v 73 ∨ ¬ v 49 ∨ ¬ v 47 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b40 : ¬ v 40 := u4x0 h.g3.c545 (neg2 b42) (neg2 b47) (neg2 b49)
  have b36 : ¬ v 36 := u3x0 (d1824 v h) (neg2 b42) (neg2 b14)
  exact u4x4 h.g5.c1042 b36 b40 (neg2 b73) b62

theorem d2969 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 73 ∨ v 39 ∨ ¬ v 31 ∨ ¬ v 33 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b40 : v 40 := u4x1 h.g6.c1125 b39 (neg2 b73) b42
  have b38 : v 38 := u4x0 h.g5.c1080 b63 (neg2 b73) b42
  exact u4x4 h.g2.c475 (neg2 b31) (neg2 b33) (neg2 b38) (neg2 b40)

theorem d2970 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 39 ∨ v 61 ∨ ¬ v 31 ∨ ¬ v 33 ∨ ¬ v 49 ∨ ¬ v 47 ∨ ¬ v 13 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b42 : v 42 := u6x0 (d2969 v h) (neg2 b73) b39 (neg2 b31) (neg2 b33) b63
  have b40 : ¬ v 40 := u4x0 h.g3.c545 (neg2 b42) (neg2 b47) (neg2 b49)
  have b37 : ¬ v 37 := u3x0 (d1788 v h) (neg2 b42) (neg2 b13)
  exact u4x4 h.g5.c1069 b37 b40 (neg2 b73) b61

theorem d2971 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b37 : v 37 := u2x1 (d1882 v h) (neg2 b72)
  exact u4x4 h.g2.c400 (neg2 b22) (neg2 b23) (neg2 b36) (neg2 b37)

theorem d2972 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 72 ∨ v 61 ∨ ¬ v 92 ∨ ¬ v 31 ∨ ¬ v 33 ∨ ¬ v 49 ∨ ¬ v 47 ∨ ¬ v 13 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b73 : ¬ v 73 := u9x0 (d2970 v h) b39 b61 (neg2 b31) (neg2 b33) (neg2 b49) (neg2 b47) (neg2 b13) b63
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d2973 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 42 ∨ v 37 ∨ v 61 ∨ ¬ v 31 ∨ ¬ v 33 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b40 : v 40 := u4x1 h.g5.c1069 b37 (neg2 b73) b61
  have b38 : v 38 := u4x0 h.g5.c1080 b63 (neg2 b73) b42
  exact u4x4 h.g2.c475 (neg2 b31) (neg2 b33) (neg2 b38) (neg2 b40)

theorem d2974 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 78 ∨ ¬ v 31 ∨ ¬ v 33 ∨ ¬ v 49 ∨ ¬ v 47 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b56 : ¬ v 56 := u4x3 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b54)
  have b52 : ¬ v 52 := u4x2 h.g2.c517 (neg2 b31) (neg2 b33) (neg2 b54)
  exact u5x5 (d2004 v h) b52 b56 (neg2 b89) b63 b78

theorem d2975 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 78 ∨ ¬ v 14 ∨ ¬ v 49 ∨ ¬ v 47 ∨ ¬ v 89 ∨ v 63 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b50 : v 50 := u7x6 (d2096 v h) b52 (neg2 b49) b63 (neg2 b47) b62 (neg2 b89)
  have b56 : v 56 := u5x1 (d2004 v h) b52 (neg2 b89) b63 b78
  exact u3x3 (d1836 v h) (neg2 b56) (neg2 b14) (neg2 b50)

theorem d2976 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 14 ∨ ¬ v 41 ∨ ¬ v 38 ∨ ¬ v 24 ∨ ¬ v 31 ∨ ¬ v 22 ∨ ¬ v 33 ∨ ¬ v 49 ∨ ¬ v 47 ∨ ¬ v 89 ∨ v 63 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b54 : ¬ v 54 := u8x0 (d2974 v h) b78 (neg2 b31) (neg2 b33) (neg2 b49) (neg2 b47) (neg2 b89) b63
  have b52 : v 52 := u8x0 (d2975 v h) b78 (neg2 b14) (neg2 b49) (neg2 b47) (neg2 b89) b63 b62
  have b50 : ¬ v 50 := u4x2 h.g2.c443 (neg2 b22) (neg2 b24) (neg2 b52)
  have b55 : ¬ v 55 := u4x3 h.g3.c560 (neg2 b38) (neg2 b41) (neg2 b52)
  exact u4x4 h.g6.c1261 b50 b54 b55 b62

theorem d2977 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 49 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 63 ∨ ¬ v 7 ∨ v 62 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b46 : ¬ v 46 := u4x2 h.g0.c123 (neg2 b7) (neg2 b13) (neg2 b49)
  have b47 : v 47 := u5x0 (d2964 v h) (neg2 b13) b48 (neg2 b7) b8
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b66 : v 66 := u11x0 (d2967 v h) (neg2 b33) (neg2 b49) (neg2 b89) (neg2 b65) (neg2 b13) b63 (neg2 b7) b62 b8 b48
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b31 : v 31 := u5x0 (d1998 v h) (neg2 b89) b35 b69 b63
  have b45 : ¬ v 45 := u4x2 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b47)
  have b77 : ¬ v 77 := u4x3 h.g6.c1190 b45 b63 b48
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b91 : ¬ v 91 := u3x0 h.g8.c1435 (neg2 b76) b46
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b39 : v 39 := u10x0 (d2972 v h) b72 b61 (neg2 b92) (neg2 b31) (neg2 b33) (neg2 b49) (neg2 b47) (neg2 b13) b63
  have b37 : ¬ v 37 := u3x0 (d1785 v h) (neg2 b39) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b7) (neg2 b13) (neg2 b39)
  have b73 : ¬ v 73 := u7x0 (d2973 v h) b42 b37 b61 (neg2 b31) (neg2 b33) b63
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b38 : v 38 := u3x2 h.g7.c1417 (neg2 b89) (neg2 b74)
  have b40 : ¬ v 40 := u4x3 h.g2.c475 (neg2 b31) (neg2 b33) (neg2 b38)
  have b41 : v 41 := u4x2 h.g5.c1074 b37 b40 b42
  have b59 : v 59 := u4x2 h.g5.c1067 b37 b40 (neg2 b74)
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b78 : v 78 := u13x0 (d2976 v h) (neg2 b14) (neg2 b41) (neg2 b38) (neg2 b24) (neg2 b31) (neg2 b22) (neg2 b33) (neg2 b49) (neg2 b47) (neg2 b89) b63 b62
  have b50 : v 50 := u2x1 (d1878 v h) (neg2 b78)
  have b51 : v 51 := u2x1 (d1884 v h) (neg2 b78)
  exact u3x3 (d2269 v h) (neg2 b66) (neg2 b50) (neg2 b51)

theorem d2979 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 71 ∨ v 61 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b70 : ¬ v 70 := u4x2 h.g5.c961 b30 b33 b61
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d2980 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 61 ∨ ¬ v 49 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 63 ∨ ¬ v 7 ∨ v 62 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b33 : ¬ v 33 := u10x0 (d2977 v h) (neg2 b49) (neg2 b89) (neg2 b65) (neg2 b13) b63 (neg2 b7) b62 b8 b48
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b30 : v 30 := u4x0 (d2979 v h) b71 b61 b33
  have b32 : ¬ v 32 := u3x1 (d1779 v h) (neg2 b7) (neg2 b30)
  have b35 : ¬ v 35 := u3x2 (d1782 v h) (neg2 b13) (neg2 b30)
  have b69 : v 69 := u5x3 (d1998 v h) b31 (neg2 b89) b35 b63
  have b66 : v 66 := u11x1 (d2965 v h) b32 b35 (neg2 b49) (neg2 b65) (neg2 b13) b63 (neg2 b7) b62 b8 b48
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  exact u2x2 (d2026 v h) (neg2 b66) (neg2 b29)

theorem d2981 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 66 ∨ ¬ v 14 ∨ ¬ v 32 ∨ ¬ v 31 ∨ v 61 ∨ ¬ v 92 ∨ ¬ v 49 ∨ ¬ v 47 ∨ ¬ v 89 ∨ ¬ v 13 ∨ v 63 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b52 : v 52 := u8x0 (d2975 v h) b78 (neg2 b14) (neg2 b49) (neg2 b47) (neg2 b89) b63 b62
  have b53 : ¬ v 53 := u4x3 h.g2.c516 (neg2 b31) (neg2 b32) (neg2 b52)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b56 : v 56 := u5x1 (d2415 v h) b53 b78 b66 (neg2 b92)
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b54 : ¬ v 54 := u4x2 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b56)
  have b51 : ¬ v 51 := u3x1 (d1800 v h) (neg2 b13) (neg2 b56)
  exact u4x4 h.g7.c1285 b51 b54 (neg2 b79) b61

theorem d2982 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 72 ∨ v 66 ∨ ¬ v 14 ∨ v 61 ∨ ¬ v 92 ∨ v 46 ∨ ¬ v 13 ∨ v 62 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b36 : v 36 := u9x0 (d1647 v h) b48 b46 b74 b39 (neg2 b13) b62 b61 b66
  have b42 : v 42 := u5x1 (d2396 v h) b39 b66 b72 (neg2 b92)
  exact u3x3 (d1824 v h) (neg2 b36) (neg2 b42) (neg2 b14)

theorem d2983 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 32 ∨ ¬ v 34 ∨ ¬ v 31 ∨ ¬ v 13 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b38 : ¬ v 38 := u4x2 h.g2.c474 (neg2 b31) (neg2 b32) (neg2 b39)
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b7) (neg2 b13) (neg2 b39)
  have b41 : ¬ v 41 := u4x3 h.g2.c479 (neg2 b32) (neg2 b34) (neg2 b39)
  exact u4x4 h.g5.c1083 b38 b63 b41 b42

theorem d2984 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 39 ∨ ¬ v 14 ∨ ¬ v 32 ∨ ¬ v 31 ∨ v 61 ∨ ¬ v 92 ∨ v 46 ∨ ¬ v 49 ∨ ¬ v 47 ∨ ¬ v 89 ∨ ¬ v 13 ∨ v 63 ∨ v 62 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b78 : v 78 := u13x0 (d2981 v h) b66 (neg2 b14) (neg2 b32) (neg2 b31) b61 (neg2 b92) (neg2 b49) (neg2 b47) (neg2 b89) (neg2 b13) b63 b62
  have b72 : v 72 := u10x1 (d2982 v h) b39 b66 (neg2 b14) b61 (neg2 b92) b46 (neg2 b13) b62 b48
  exact u2x2 (d1616 v h) (neg2 b78) (neg2 b72)

theorem d2985 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 22 ∨ ¬ v 32 ∨ ¬ v 31 ∨ ¬ v 24 ∨ ¬ v 92 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b53 : ¬ v 53 := u4x3 h.g2.c516 (neg2 b31) (neg2 b32) (neg2 b52)
  have b50 : ¬ v 50 := u4x2 h.g2.c443 (neg2 b22) (neg2 b24) (neg2 b52)
  have b54 : ¬ v 54 := u4x3 h.g3.c559 (neg2 b38) (neg2 b40) (neg2 b52)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  exact u4x4 (d1595 v h) b50 b62 b80 b54

theorem d2986 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 49 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 63 ∨ ¬ v 7 ∨ v 62 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b33 : ¬ v 33 := u10x0 (d2977 v h) (neg2 b49) (neg2 b89) (neg2 b65) (neg2 b13) b63 (neg2 b7) b62 b8 b48
  have b46 : ¬ v 46 := u4x2 h.g0.c123 (neg2 b7) (neg2 b13) (neg2 b49)
  have b47 : v 47 := u5x0 (d2964 v h) (neg2 b13) b48 (neg2 b7) b8
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b31 : v 31 := u11x0 (d2980 v h) b61 (neg2 b49) (neg2 b89) (neg2 b65) (neg2 b13) b63 (neg2 b7) b62 b8 b48
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b70 : ¬ v 70 := u4x2 h.g5.c934 b29 b33 b62
  have b34 : v 34 := u4x2 h.g5.c937 b29 b33 b62
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b30 : ¬ v 30 := u3x2 (d1779 v h) (neg2 b7) (neg2 b32)
  have b59 : v 59 := u4x2 h.g5.c958 b30 b33 b61
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b39 : ¬ v 39 := u7x0 (d2983 v h) (neg2 b32) (neg2 b34) (neg2 b31) (neg2 b13) b63 (neg2 b7)
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b66 : v 66 := u15x0 (d2984 v h) b39 (neg2 b14) (neg2 b32) (neg2 b31) b61 (neg2 b92) b46 (neg2 b49) (neg2 b47) (neg2 b89) (neg2 b13) b63 b62 b48
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b42 : ¬ v 42 := u6x0 (d2968 v h) (neg2 b14) (neg2 b73) (neg2 b49) (neg2 b47) b62
  have b40 : v 40 := u4x1 h.g6.c1125 b39 (neg2 b73) b42
  have b38 : v 38 := u4x0 h.g5.c1080 b63 (neg2 b73) b42
  have b52 : ¬ v 52 := u9x0 (d2985 v h) (neg2 b38) (neg2 b40) (neg2 b22) (neg2 b32) (neg2 b31) (neg2 b24) (neg2 b92) b62
  have b50 : v 50 := u7x6 (d2096 v h) b52 (neg2 b49) b63 (neg2 b47) b62 (neg2 b89)
  have b78 : v 78 := u8x1 (d2975 v h) b52 (neg2 b14) (neg2 b49) (neg2 b47) (neg2 b89) b63 b62
  have b51 : ¬ v 51 := u3x2 (d2269 v h) (neg2 b66) (neg2 b50)
  exact u2x2 (d1884 v h) (neg2 b78) b51

theorem d2987 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 63 ∨ ¬ v 7 ∨ v 62 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b46 : ¬ v 46 := u4x2 h.g0.c123 (neg2 b7) (neg2 b13) (neg2 b49)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b33 : ¬ v 33 := u10x0 (d2977 v h) (neg2 b49) (neg2 b89) (neg2 b65) (neg2 b13) b63 (neg2 b7) b62 b8 b48
  have b92 : ¬ v 92 := u10x0 (d2986 v h) (neg2 b49) (neg2 b89) (neg2 b65) (neg2 b13) b63 (neg2 b7) b62 b8 b48
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b66 : v 66 := u5x4 (d2163 v h) b46 (neg2 b91) b75 b48
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b28 : ¬ v 28 := u3x0 (d1776 v h) (neg2 b13) (neg2 b23)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b70 : ¬ v 70 := u4x2 h.g5.c934 b29 b33 b62
  have b24 : v 24 := u4x0 h.g4.c891 b63 (neg2 b67) b28
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b30 : v 30 := u4x0 (d2290 v h) b33 b70 b59
  have b31 : v 31 := u3x2 h.g7.c1416 (neg2 b89) (neg2 b71)
  exact u4x4 h.g1.c385 (neg2 b23) (neg2 b24) (neg2 b30) (neg2 b31)

theorem d2988 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 39 ∨ ¬ v 14 ∨ ¬ v 35 ∨ v 66 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b42 : v 42 := u5x1 (d2396 v h) b39 b66 b72 (neg2 b92)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b40 : ¬ v 40 := u4x2 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b42)
  have b36 : ¬ v 36 := u3x0 (d1824 v h) (neg2 b42) (neg2 b14)
  exact u4x4 h.g5.c1042 b36 b40 (neg2 b73) b62

theorem d2989 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 14 ∨ ¬ v 35 ∨ v 64 ∨ v 66 ∨ ¬ v 33 ∨ v 26 ∨ ¬ v 24 ∨ ¬ v 92 ∨ v 63 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b72 : v 72 := u8x0 (d2988 v h) b39 (neg2 b14) (neg2 b35) b66 (neg2 b33) (neg2 b92) b62
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b42 : ¬ v 42 := u3x1 (d1824 v h) (neg2 b36) (neg2 b14)
  have b67 : v 67 := u4x2 h.g6.c1104 b39 b66 b42
  have b38 : v 38 := u4x0 h.g5.c1077 b63 b64 b42
  have b22 : v 22 := u4x0 h.g4.c854 b26 (neg2 b67) (neg2 b68)
  exact u4x4 h.g2.c401 (neg2 b22) (neg2 b24) (neg2 b36) (neg2 b38)

theorem d2990 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 33 ∨ ¬ v 24 ∨ ¬ v 92 ∨ v 49 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 63 ∨ ¬ v 7 ∨ v 62 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b47 : v 47 := u5x0 (d2964 v h) (neg2 b13) b48 (neg2 b7) b8
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b26 : ¬ v 26 := u4x1 h.g2.c433 (neg2 b24) (neg2 b45) (neg2 b47)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b19 : ¬ v 19 := u4x1 h.g1.c352 (neg2 b18) (neg2 b46) (neg2 b47)
  have b64 : ¬ v 64 := u4x2 h.g4.c800 b16 b19 (neg2 b65)
  have b59 : v 59 := u4x2 h.g4.c797 b16 b19 (neg2 b65)
  have b35 : v 35 := u4x3 h.g5.c969 b31 b63 b64
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b39 : v 39 := u11x0 (d2989 v h) (neg2 b14) (neg2 b35) b64 b66 (neg2 b33) b26 (neg2 b24) (neg2 b92) b63 b62
  have b38 : ¬ v 38 := u4x0 h.g3.c537 (neg2 b39) (neg2 b45) (neg2 b46)
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b7) (neg2 b13) (neg2 b39)
  exact u4x4 h.g5.c1077 b38 b63 b64 b42

theorem d2991 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 14 ∨ ¬ v 73 ∨ ¬ v 35 ∨ ¬ v 33 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b40 : ¬ v 40 := u4x2 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b42)
  have b36 : ¬ v 36 := u3x0 (d1824 v h) (neg2 b42) (neg2 b14)
  exact u4x4 h.g5.c1042 b36 b40 (neg2 b73) b62

theorem d2992 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 73 ∨ v 39 ∨ ¬ v 45 ∨ ¬ v 47 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b40 : v 40 := u4x1 h.g6.c1125 b39 (neg2 b73) b42
  have b38 : v 38 := u4x0 h.g5.c1080 b63 (neg2 b73) b42
  exact u4x4 h.g3.c538 (neg2 b38) (neg2 b40) (neg2 b45) (neg2 b47)

theorem d2993 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 35 ∨ v 72 ∨ ¬ v 33 ∨ v 61 ∨ ¬ v 92 ∨ ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 13 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b42 : v 42 := u6x0 (d2992 v h) (neg2 b73) b39 (neg2 b45) (neg2 b47) b63
  have b40 : ¬ v 40 := u4x2 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b42)
  have b37 : ¬ v 37 := u3x0 (d1788 v h) (neg2 b42) (neg2 b13)
  exact u4x4 h.g5.c1069 b37 b40 (neg2 b73) b61

theorem d2994 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 37 ∨ ¬ v 39 ∨ v 16 ∨ ¬ v 18 ∨ v 61 ∨ ¬ v 65 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b19 : v 19 := u4x1 h.g4.c797 b16 b59 (neg2 b65)
  have b40 : v 40 := u4x1 h.g5.c1066 b37 b59 b61
  exact u4x4 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39) (neg2 b40)

theorem d2995 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 42 ∨ ¬ v 39 ∨ v 16 ∨ ¬ v 18 ∨ ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 65 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b19 : ¬ v 19 := u4x1 h.g1.c331 (neg2 b18) (neg2 b39) (neg2 b40)
  have b38 : ¬ v 38 := u4x0 h.g3.c538 (neg2 b40) (neg2 b45) (neg2 b47)
  have b64 : ¬ v 64 := u4x2 h.g4.c800 b16 b19 (neg2 b65)
  exact u4x4 h.g5.c1077 b38 b63 b64 b42

theorem d2996 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 54 ∨ v 78 ∨ ¬ v 14 ∨ ¬ v 89 ∨ v 63 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b80 : ¬ v 80 := u3x1 h.g7.c1419 (neg2 b89) b52
  have b56 : v 56 := u5x1 (d2004 v h) b52 (neg2 b89) b63 b78
  have b50 : v 50 := u4x0 (d1595 v h) b62 b80 b54
  exact u3x3 (d1836 v h) (neg2 b56) (neg2 b14) (neg2 b50)

theorem d2997 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 14 ∨ ¬ v 38 ∨ ¬ v 41 ∨ ¬ v 35 ∨ ¬ v 22 ∨ ¬ v 33 ∨ ¬ v 24 ∨ ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 89 ∨ v 63 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b54 : ¬ v 54 := u8x0 (d2008 v h) (neg2 b45) (neg2 b47) (neg2 b33) (neg2 b89) (neg2 b35) b63 b78
  have b52 : v 52 := u7x0 (d2996 v h) b54 b78 (neg2 b14) (neg2 b89) b63 b62
  have b55 : ¬ v 55 := u4x3 h.g3.c560 (neg2 b38) (neg2 b41) (neg2 b52)
  have b50 : ¬ v 50 := u4x2 h.g2.c443 (neg2 b22) (neg2 b24) (neg2 b52)
  exact u4x4 h.g6.c1261 b50 b54 b55 b62

theorem d2998 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b50 : v 50 := u2x1 (d1878 v h) (neg2 b78)
  have b51 : v 51 := u2x1 (d1884 v h) (neg2 b78)
  exact u3x3 (d2269 v h) (neg2 b66) (neg2 b50) (neg2 b51)

theorem d2999 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 92 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 63 ∨ ¬ v 7 ∨ v 62 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b49 : ¬ v 49 := u9x0 (d2987 v h) (neg2 b89) (neg2 b65) (neg2 b13) b63 (neg2 b7) b62 b8 b48
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b47 : v 47 := u5x0 (d2964 v h) (neg2 b13) b48 (neg2 b7) b8
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b66 : v 66 := u12x0 (d2990 v h) (neg2 b33) (neg2 b24) (neg2 b92) b49 (neg2 b65) (neg2 b13) b63 (neg2 b7) b62 b8 b48
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b39 : v 39 := u10x0 (d2993 v h) (neg2 b35) b72 (neg2 b33) b61 (neg2 b92) (neg2 b45) (neg2 b47) (neg2 b13) b63
  have b37 : ¬ v 37 := u3x0 (d1785 v h) (neg2 b39) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b7) (neg2 b13) (neg2 b39)
  have b59 : v 59 := u7x0 (d2994 v h) b37 (neg2 b39) b16 (neg2 b18) b61 (neg2 b65)
  have b40 : ¬ v 40 := u9x0 (d2995 v h) b42 (neg2 b39) b16 (neg2 b18) (neg2 b45) (neg2 b47) (neg2 b65) b63
  have b41 : v 41 := u4x2 h.g5.c1074 b37 b40 b42
  have b73 : ¬ v 73 := u4x2 h.g5.c1071 b37 b40 b42
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b38 : v 38 := u3x2 h.g7.c1417 (neg2 b89) (neg2 b74)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  exact u13x13 (d2997 v h) b78 (neg2 b14) (neg2 b38) (neg2 b41) (neg2 b35) (neg2 b22) (neg2 b33) (neg2 b24) (neg2 b45) (neg2 b47) (neg2 b89) b63 b62

theorem d3000 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 33 ∨ v 26 ∨ v 61 ∨ ¬ v 68 ∨ ¬ v 89 ∨ ¬ v 13 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b30 : v 30 := u4x0 (d2979 v h) b71 b61 b33
  have b32 : ¬ v 32 := u3x1 (d1779 v h) (neg2 b7) (neg2 b30)
  have b35 : ¬ v 35 := u3x2 (d1782 v h) (neg2 b13) (neg2 b30)
  have b69 : v 69 := u5x3 (d1998 v h) b31 (neg2 b89) b35 b63
  have b67 : v 67 := u4x2 h.g5.c1014 b32 b33 b35
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b23 : v 23 := u4x0 h.g4.c881 b26 (neg2 b67) (neg2 b68)
  have b22 : v 22 := u4x0 h.g4.c854 b26 (neg2 b67) (neg2 b68)
  exact u4x4 h.g1.c379 (neg2 b22) (neg2 b23) (neg2 b29) (neg2 b30)

theorem d3001 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ ¬ v 40 ∨ ¬ v 42 ∨ ¬ v 14 ∨ v 78 ∨ ¬ v 89 ∨ v 63 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b56 : v 56 := u5x1 (d2004 v h) b52 (neg2 b89) b63 b78
  have b54 : v 54 := u7x1 (d2996 v h) b52 b78 (neg2 b14) (neg2 b89) b63 b62
  exact u4x4 h.g3.c566 (neg2 b40) (neg2 b42) (neg2 b54) (neg2 b56)

theorem d3002 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 63 ∨ ¬ v 7 ∨ v 62 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b49 : ¬ v 49 := u9x0 (d2987 v h) (neg2 b89) (neg2 b65) (neg2 b13) b63 (neg2 b7) b62 b8 b48
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b47 : v 47 := u5x0 (d2964 v h) (neg2 b13) b48 (neg2 b7) b8
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b26 : ¬ v 26 := u4x1 h.g2.c433 (neg2 b24) (neg2 b45) (neg2 b47)
  have b33 : ¬ v 33 := u10x0 (d2999 v h) (neg2 b92) (neg2 b89) (neg2 b65) (neg2 b13) b63 (neg2 b7) b62 b8 b48
  have b31 : v 31 := u9x0 (d3000 v h) b33 b26 b61 (neg2 b68) (neg2 b89) (neg2 b13) b63 (neg2 b7)
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b70 : ¬ v 70 := u4x2 h.g5.c934 b29 b33 b62
  have b34 : v 34 := u4x2 h.g5.c937 b29 b33 b62
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b27 : ¬ v 27 := u4x1 h.g1.c392 (neg2 b24) (neg2 b31) (neg2 b34)
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b46 : ¬ v 46 := u5x3 (d1598 v h) (neg2 b71) (neg2 b45) (neg2 b89) (neg2 b92)
  have b23 : v 23 := u4x0 h.g4.c884 b26 b27 (neg2 b68)
  have b30 : ¬ v 30 := u3x2 (d1779 v h) (neg2 b7) (neg2 b32)
  have b39 : ¬ v 39 := u7x0 (d2983 v h) (neg2 b32) (neg2 b34) (neg2 b31) (neg2 b13) b63 (neg2 b7)
  have b66 : v 66 := u4x1 h.g6.c1218 b46 b48 b49
  have b59 : v 59 := u4x2 h.g5.c958 b30 b33 b61
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b42 : v 42 := u6x0 (d2992 v h) (neg2 b73) b39 (neg2 b45) (neg2 b47) b63
  have b37 : ¬ v 37 := u3x0 (d1788 v h) (neg2 b42) (neg2 b13)
  have b40 : v 40 := u4x1 h.g5.c1069 b37 (neg2 b73) b61
  have b52 : v 52 := u8x0 (d3001 v h) (neg2 b40) (neg2 b42) (neg2 b14) b78 (neg2 b89) b63 b62
  have b51 : ¬ v 51 := u4x2 h.g2.c448 (neg2 b23) (neg2 b24) (neg2 b52)
  have b54 : ¬ v 54 := u4x3 h.g3.c580 (neg2 b45) (neg2 b47) (neg2 b52)
  have b55 : ¬ v 55 := u4x3 h.g2.c518 (neg2 b31) (neg2 b34) (neg2 b52)
  exact u4x4 h.g7.c1288 b51 b54 b55 b61

theorem d3003 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 71 ∨ v 31 ∨ ¬ v 33 ∨ ¬ v 91 ∨ v 75 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 63 ∨ ¬ v 7 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b47 : v 47 := u5x0 (d2964 v h) (neg2 b13) b48 (neg2 b7) b8
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b32 : ¬ v 32 := u4x0 h.g2.c499 (neg2 b33) (neg2 b46) (neg2 b47)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b61 : v 61 := u9x1 (d2909 v h) (neg2 b69) b66 (neg2 b65) (neg2 b91) b63 (neg2 b47) (neg2 b7) b48
  have b35 : ¬ v 35 := u3x2 (d1782 v h) (neg2 b13) (neg2 b30)
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  exact u3x3 (d1817 v h) (neg2 b34) (neg2 b12) (neg2 b29)

theorem d3004 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 91 ∨ ¬ v 45 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 63 ∨ ¬ v 7 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b47 : v 47 := u5x0 (d2964 v h) (neg2 b13) b48 (neg2 b7) b8
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b66 : v 66 := u12x0 (d3003 v h) b71 b31 (neg2 b33) (neg2 b91) b75 (neg2 b65) (neg2 b13) b63 (neg2 b7) b8 b48
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b32 : ¬ v 32 := u4x2 h.g0.c81 (neg2 b7) (neg2 b13) (neg2 b35)
  exact u3x3 h.g8.c1433 (neg2 b91) (neg2 b70) b32

theorem d3005 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 66 ∨ v 31 ∨ v 33 ∨ ¬ v 91 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 63 ∨ ¬ v 7 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b47 : v 47 := u5x0 (d2964 v h) (neg2 b13) b48 (neg2 b7) b8
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b61 : v 61 := u9x1 (d2909 v h) (neg2 b69) b66 (neg2 b65) (neg2 b91) b63 (neg2 b47) (neg2 b7) b48
  have b35 : ¬ v 35 := u3x2 (d1782 v h) (neg2 b13) (neg2 b30)
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b34 : v 34 := u4x2 h.g5.c993 b31 b33 b35
  exact u3x3 (d1817 v h) (neg2 b34) (neg2 b12) (neg2 b29)

theorem d3006 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 31 ∨ ¬ v 91 ∨ ¬ v 89 ∨ ¬ v 13 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b32 : ¬ v 32 := u4x2 h.g0.c81 (neg2 b7) (neg2 b13) (neg2 b35)
  exact u3x3 h.g8.c1433 (neg2 b91) (neg2 b70) b32

theorem d3007 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 33 ∨ ¬ v 91 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 63 ∨ ¬ v 7 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : v 69 := u7x0 (d3006 v h) b31 (neg2 b91) (neg2 b89) (neg2 b13) b63 (neg2 b7)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b66 : v 66 := u11x1 (d3005 v h) (neg2 b69) b31 b33 (neg2 b91) (neg2 b65) (neg2 b13) b63 (neg2 b7) b8 b48
  exact u2x2 (d2026 v h) (neg2 b66) (neg2 b29)

theorem d3008 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 39 ∨ v 66 ∨ ¬ v 34 ∨ ¬ v 31 ∨ ¬ v 91 ∨ ¬ v 89 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b12 : v 12 := u3x1 (d1870 v h) b68 b8
  have b41 : v 41 := u4x2 h.g6.c1108 b39 b66 b68
  have b74 : v 74 := u5x1 (d2888 v h) b39 (neg2 b12) b68 (neg2 b91)
  have b38 : ¬ v 38 := u4x2 h.g2.c476 (neg2 b31) (neg2 b34) (neg2 b41)
  exact u3x3 h.g7.c1417 (neg2 b89) (neg2 b74) b38

theorem d3009 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 67 ∨ ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b26 : ¬ v 26 := u4x1 h.g2.c433 (neg2 b24) (neg2 b45) (neg2 b47)
  have b23 : ¬ v 23 := u4x0 h.g1.c385 (neg2 b24) (neg2 b30) (neg2 b31)
  exact u4x4 h.g4.c881 b23 b26 (neg2 b67) (neg2 b68)

theorem d3010 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 68 ∨ ¬ v 34 ∨ ¬ v 31 ∨ ¬ v 91 ∨ v 75 ∨ ¬ v 47 ∨ ¬ v 89 ∨ ¬ v 7 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b12 : v 12 := u3x1 (d1870 v h) b68 b8
  have b6 : ¬ v 6 := u4x0 h.g0.c203 (neg2 b12) (neg2 b31) (neg2 b34)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b39 : v 39 := u8x1 (d3008 v h) b68 b66 (neg2 b34) (neg2 b31) (neg2 b91) (neg2 b89) b8
  have b37 : ¬ v 37 := u3x0 (d1785 v h) (neg2 b39) (neg2 b7)
  have b40 : ¬ v 40 := u4x1 h.g3.c541 (neg2 b39) (neg2 b46) (neg2 b47)
  exact u4x4 h.g5.c1066 b37 b40 b59 b61

theorem d3011 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 7 ∨ v 8 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : ¬ v 62 := u4x0 (d2952 v h) b8 b48 (neg2 b60)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b5 : ¬ v 5 := u6x0 (d2962 v h) b63 (neg2 b7) b8 b48 (neg2 b60)
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b47 : v 47 := u5x0 (d2964 v h) (neg2 b13) b48 (neg2 b7) b8
  have b49 : ¬ v 49 := u9x0 (d2987 v h) (neg2 b89) (neg2 b65) (neg2 b13) b63 (neg2 b7) b62 b8 b48
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b92 : ¬ v 92 := u9x0 (d3002 v h) (neg2 b89) (neg2 b65) (neg2 b13) b63 (neg2 b7) b62 b8 b48
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b33 : ¬ v 33 := u10x0 (d3004 v h) (neg2 b91) (neg2 b45) (neg2 b89) (neg2 b65) (neg2 b13) b63 (neg2 b7) b8 b48
  have b31 : v 31 := u10x0 (d3007 v h) b33 (neg2 b91) (neg2 b89) (neg2 b65) (neg2 b13) b63 (neg2 b7) b8 b48
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b70 : ¬ v 70 := u4x2 h.g5.c934 b29 b33 b62
  have b34 : v 34 := u4x2 h.g5.c937 b29 b33 b62
  have b30 : v 30 := u4x0 (d2290 v h) b33 b70 b59
  have b68 : ¬ v 68 := u7x0 (d3009 v h) (neg2 b30) (neg2 b31) (neg2 b67) (neg2 b45) (neg2 b47) (neg2 b89)
  have b12 : v 12 := u3x1 (d1870 v h) b68 b8
  have b6 : ¬ v 6 := u4x0 h.g0.c203 (neg2 b12) (neg2 b31) (neg2 b34)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b66 : v 66 := u11x0 (d3010 v h) b68 (neg2 b34) (neg2 b31) (neg2 b91) b75 (neg2 b47) (neg2 b89) (neg2 b7) b8 b48
  have b24 : ¬ v 24 := u7x1 (d2116 v h) (neg2 b30) b59 b49 (neg2 b45) b61 (neg2 b31)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b28 : v 28 := u4x3 h.g5.c900 b24 (neg2 b66) (neg2 b67)
  exact u3x3 (d1776 v h) (neg2 b28) (neg2 b13) (neg2 b23)

theorem d3012 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 7 ∨ v 8 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b63 : v 63 := u5x0 (d3011 v h) (neg2 b7) b8 b48 (neg2 b60)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b5 : v 5 := u3x0 (d1840 v h) (neg2 b60) b65
  have b47 : v 47 := u7x2 (d2890 v h) (neg2 b92) b18 (neg2 b7) (neg2 b5) b8 b48
  have b49 : ¬ v 49 := u7x0 (d2944 v h) (neg2 b63) (neg2 b47) (neg2 b7) (neg2 b5) b8 b48
  have b46 : ¬ v 46 := u7x1 (d2948 v h) (neg2 b92) (neg2 b63) (neg2 b47) (neg2 b7) (neg2 b5) b8
  exact u4x4 h.g6.c1218 b46 b66 b48 b49

theorem d3013 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 45 ∨ v 44 ∨ v 18 ∨ ¬ v 63 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b61 : v 61 := u4x3 h.g6.c1180 b44 b47 b48
  have b65 : v 65 := u4x3 h.g6.c1207 b45 b47 b48
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b20 : v 20 := u4x2 h.g4.c821 b18 (neg2 b63) (neg2 b65)
  exact u3x3 (d1805 v h) (neg2 b20) (neg2 b12) (neg2 b15)

theorem d3014 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 33 ∨ ¬ v 91 ∨ ¬ v 63 ∨ ¬ v 7 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b44 : ¬ v 44 := u3x0 (d1791 v h) (neg2 b7) (neg2 b46)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b64 : ¬ v 64 := u3x1 h.g8.c1432 (neg2 b91) b18
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b45 : ¬ v 45 := u4x2 h.g0.c117 (neg2 b5) (neg2 b7) (neg2 b46)
  have b47 : v 47 := u7x0 (d3013 v h) b45 b44 b18 (neg2 b63) b8 b48
  have b39 : ¬ v 39 := u7x0 (d2949 v h) (neg2 b46) (neg2 b63) (neg2 b47) (neg2 b7) (neg2 b5) b8
  exact u11x11 (d2950 v h) (neg2 b33) b39 b64 b59 (neg2 b91) (neg2 b46) b72 b69 b66 (neg2 b47) (neg2 b5)

theorem d3015 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 7 ∨ v 8 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b63 : v 63 := u5x0 (d3011 v h) (neg2 b7) b8 b48 (neg2 b60)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b92 : ¬ v 92 := u5x0 (d3012 v h) (neg2 b7) b8 b48 (neg2 b60)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b64 : ¬ v 64 := u3x1 h.g8.c1432 (neg2 b91) b18
  have b88 : ¬ v 88 := u2x0 h.g7.c1404 b64
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b5 : ¬ v 5 := u7x0 (d3014 v h) (neg2 b33) (neg2 b91) (neg2 b63) (neg2 b7) b8 b48
  have b87 : ¬ v 87 := u2x0 (d1885 v h) b5
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b47 : v 47 := u5x0 (d2964 v h) (neg2 b13) b48 (neg2 b7) b8
  have b20 : v 20 := u4x2 h.g4.c821 b18 (neg2 b63) (neg2 b65)
  have b32 : ¬ v 32 := u4x0 h.g2.c499 (neg2 b33) (neg2 b46) (neg2 b47)
  have b12 : ¬ v 12 := u3x1 (d1805 v h) (neg2 b20) (neg2 b15)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b68 : v 68 := u3x0 (d1870 v h) b12 b8
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b31 : v 31 := u3x2 h.g7.c1416 (neg2 b89) (neg2 b71)
  have b34 : v 34 := u4x2 h.g5.c1001 b32 b66 (neg2 b71)
  have b27 : ¬ v 27 := u4x1 h.g1.c392 (neg2 b24) (neg2 b31) (neg2 b34)
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b23 : v 23 := u4x0 h.g4.c884 b26 b27 (neg2 b68)
  have b28 : v 28 := u5x2 (d2360 v h) (neg2 b67) b26 (neg2 b15) (neg2 b16)
  exact u3x3 (d1776 v h) (neg2 b28) (neg2 b13) (neg2 b23)

theorem d3016 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 33 ∨ ¬ v 91 ∨ v 18 ∨ v 69 ∨ ¬ v 15 ∨ ¬ v 7 ∨ v 62 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b64 : ¬ v 64 := u3x1 h.g8.c1432 (neg2 b91) b18
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b70 : v 70 := u6x0 (d2951 v h) b33 b64 b59 b69 (neg2 b5)
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b29 : v 29 := u4x0 h.g5.c934 b33 (neg2 b70) b62
  have b31 : ¬ v 31 := u4x2 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b32)
  have b35 : ¬ v 35 := u5x0 (d2175 v h) (neg2 b15) b8 b18 (neg2 b29)
  exact u4x4 h.g5.c987 b31 b33 b64 b35

theorem d3017 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 8 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b62 : ¬ v 62 := u4x0 (d2952 v h) b8 b48 (neg2 b60)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b63 : v 63 := u5x0 (d3011 v h) (neg2 b7) b8 b48 (neg2 b60)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b92 : ¬ v 92 := u5x0 (d3012 v h) (neg2 b7) b8 b48 (neg2 b60)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b33 : ¬ v 33 := u5x0 (d3015 v h) (neg2 b7) b8 b48 (neg2 b60)
  have b5 : ¬ v 5 := u9x0 (d3016 v h) b33 (neg2 b91) b18 b69 (neg2 b15) (neg2 b7) b62 b8
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b20 : v 20 := u4x2 h.g4.c821 b18 (neg2 b63) (neg2 b65)
  have b12 : ¬ v 12 := u3x1 (d1805 v h) (neg2 b20) (neg2 b15)
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b29 : ¬ v 29 := u3x2 (d2061 v h) (neg2 b63) (neg2 b30)
  have b34 : ¬ v 34 := u4x3 h.g1.c304 (neg2 b16) (neg2 b20) (neg2 b30)
  exact u4x4 h.g5.c937 b29 b33 b34 b62

theorem d3018 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 13 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b45 : ¬ v 45 := u3x2 (d1790 v h) (neg2 b44) (neg2 b5)
  have b49 : ¬ v 49 := u3x2 (d1794 v h) (neg2 b44) (neg2 b13)
  exact u4x4 h.g6.c1191 b45 b63 b48 b49

theorem d3019 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 89 ∨ ¬ v 65 ∨ v 35 ∨ ¬ v 47 ∨ v 75 ∨ ¬ v 5 ∨ v 63 ∨ v 61 ∨ v 7 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b64 : v 64 := u4x2 h.g5.c969 b31 b63 b35
  have b69 : v 69 := u5x3 (d1998 v h) b31 (neg2 b89) b35 b63
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b19 : ¬ v 19 := u9x2 (d2164 v h) b7 b61 b75 b48 (neg2 b47) (neg2 b5) (neg2 b89) (neg2 b29)
  exact u6x6 (d2148 v h) b19 (neg2 b30) (neg2 b64) b61 (neg2 b65) (neg2 b29)

theorem d3020 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 66 ∨ ¬ v 33 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 92 ∨ ¬ v 68 ∨ ¬ v 13 ∨ v 7 ∨ v 62 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b44 : ¬ v 44 := u5x0 (d3018 v h) (neg2 b5) b63 (neg2 b13) b48
  have b47 : v 47 := u4x1 h.g6.c1180 b44 b48 b61
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b45 : ¬ v 45 := u4x2 h.g0.c120 (neg2 b5) (neg2 b13) (neg2 b49)
  have b65 : v 65 := u4x3 h.g6.c1189 b45 b63 b48
  have b88 : ¬ v 88 := u5x2 (d2903 v h) b45 b75 b63 b48
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b31 : v 31 := u11x0 (d3019 v h) (neg2 b89) (neg2 b65) b35 (neg2 b47) b75 (neg2 b5) b63 b61 b7 b48
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b59 : v 59 := u5x2 (d2638 v h) (neg2 b31) (neg2 b24) (neg2 b5) b61
  have b67 : ¬ v 67 := u4x2 h.g4.c881 b23 b26 (neg2 b68)
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b32 : v 32 := u4x0 h.g5.c996 b66 b67 b35
  have b78 : v 78 := u13x0 (d2981 v h) b66 (neg2 b14) (neg2 b32) (neg2 b31) b61 (neg2 b92) (neg2 b49) (neg2 b47) (neg2 b89) (neg2 b13) b63 b62
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  have b50 : v 50 := u2x1 (d1878 v h) (neg2 b78)
  have b51 : v 51 := u2x1 (d1884 v h) (neg2 b78)
  have b72 : ¬ v 72 := u2x1 (d1616 v h) (neg2 b78)
  have b39 : v 39 := u10x0 (d2982 v h) b72 b66 (neg2 b14) b61 (neg2 b92) b46 (neg2 b13) b62 b48
  have b56 : ¬ v 56 := u3x0 (d1836 v h) (neg2 b14) (neg2 b50)
  have b52 : ¬ v 52 := u3x1 (d1796 v h) (neg2 b5) (neg2 b51)
  have b40 : ¬ v 40 := u4x3 h.g2.c478 (neg2 b32) (neg2 b33) (neg2 b39)
  have b53 : v 53 := u4x0 h.g7.c1320 b66 b67 b56
  have b55 : v 55 := u4x2 h.g7.c1299 b52 b63 b56
  have b36 : ¬ v 36 := u4x0 h.g3.c549 (neg2 b39) (neg2 b50) (neg2 b53)
  exact u6x6 (d2137 v h) b40 b36 (neg2 b53) (neg2 b55) b62 (neg2 b92)

theorem d3021 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 35 ∨ ¬ v 14 ∨ v 67 ∨ v 66 ∨ ¬ v 33 ∨ ¬ v 92 ∨ ¬ v 13 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b72 : v 72 := u8x0 (d2988 v h) b39 (neg2 b14) (neg2 b35) b66 (neg2 b33) (neg2 b92) b62
  have b42 : v 42 := u4x3 h.g6.c1104 b39 b66 b67
  have b37 : v 37 := u2x1 (d1882 v h) (neg2 b72)
  exact u3x3 (d1788 v h) (neg2 b37) (neg2 b42) (neg2 b13)

theorem d3022 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 38 ∨ ¬ v 35 ∨ ¬ v 14 ∨ ¬ v 33 ∨ v 63 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b42 : v 42 := u4x3 h.g5.c1080 b38 b63 (neg2 b73)
  exact u6x6 (d2991 v h) (neg2 b42) (neg2 b14) (neg2 b73) (neg2 b35) (neg2 b33) b62

theorem d3023 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 33 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 92 ∨ ¬ v 68 ∨ ¬ v 13 ∨ v 7 ∨ v 62 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b44 : ¬ v 44 := u5x0 (d3018 v h) (neg2 b5) b63 (neg2 b13) b48
  have b47 : v 47 := u4x1 h.g6.c1180 b44 b48 b61
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b49 : ¬ v 49 := u12x0 (d3020 v h) b66 (neg2 b33) (neg2 b5) b63 (neg2 b92) (neg2 b68) (neg2 b13) b7 b62 b8 b48
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b67 : ¬ v 67 := u7x0 (d2904 v h) (neg2 b45) b61 (neg2 b68) b63 (neg2 b5) b48
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b32 : ¬ v 32 := u4x0 h.g2.c499 (neg2 b33) (neg2 b46) (neg2 b47)
  have b14 : v 14 := u3x1 (d1866 v h) b67 b8
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b35 : v 35 := u4x3 h.g5.c996 b32 b66 b67
  have b30 : ¬ v 30 := u3x1 (d1782 v h) (neg2 b13) (neg2 b35)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b88 : ¬ v 88 := u7x5 (d2797 v h) (neg2 b33) (neg2 b47) (neg2 b92) (neg2 b45) (neg2 b46) b69
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b65 : v 65 := u4x3 h.g5.c970 b31 b63 (neg2 b70)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b19 : ¬ v 19 := u4x1 h.g1.c352 (neg2 b18) (neg2 b46) (neg2 b47)
  have b39 : v 39 := u9x0 (d3021 v h) (neg2 b35) (neg2 b14) b67 b66 (neg2 b33) (neg2 b92) (neg2 b13) b62
  have b38 : ¬ v 38 := u4x0 h.g3.c537 (neg2 b39) (neg2 b45) (neg2 b46)
  have b74 : ¬ v 74 := u3x1 h.g7.c1417 (neg2 b89) b38
  have b73 : ¬ v 73 := u7x0 (d3022 v h) b38 (neg2 b35) (neg2 b14) (neg2 b33) b63 b62
  have b72 : v 72 := u3x0 h.g8.c1446 b73 b74
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b15 : ¬ v 15 := u4x0 h.g1.c318 (neg2 b18) (neg2 b36) (neg2 b39)
  have b42 : ¬ v 42 := u3x1 (d1824 v h) (neg2 b36) (neg2 b14)
  have b64 : ¬ v 64 := u4x2 h.g4.c772 b15 b19 b62
  exact u4x4 h.g5.c1077 b38 b63 b64 b42

theorem d3024 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 92 ∨ ¬ v 68 ∨ ¬ v 13 ∨ v 7 ∨ v 62 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b44 : ¬ v 44 := u5x0 (d3018 v h) (neg2 b5) b63 (neg2 b13) b48
  have b47 : v 47 := u4x1 h.g6.c1180 b44 b48 b61
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b66 : v 66 := u11x0 (d3023 v h) (neg2 b33) (neg2 b5) b63 (neg2 b92) (neg2 b68) (neg2 b13) b7 b62 b8 b48
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b89 : ¬ v 89 := u3x0 h.g7.c1415 (neg2 b68) b24
  have b67 : ¬ v 67 := u4x2 h.g4.c890 b24 b63 (neg2 b68)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b14 : v 14 := u3x1 (d1866 v h) b67 b8
  have b45 : v 45 := u5x0 (d2903 v h) b75 (neg2 b88) b63 b48
  have b73 : ¬ v 73 := u6x0 (d2928 v h) b61 (neg2 b88) (neg2 b45) (neg2 b47) (neg2 b5)
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b39 : v 39 := u5x0 (d2929 v h) b73 (neg2 b92) (neg2 b14) b67
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b34 : v 34 := u4x2 h.g5.c974 b31 b63 (neg2 b71)
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b41 : ¬ v 41 := u4x3 h.g2.c479 (neg2 b32) (neg2 b34) (neg2 b39)
  have b40 : ¬ v 40 := u4x3 h.g2.c478 (neg2 b32) (neg2 b33) (neg2 b39)
  have b38 : v 38 := u4x0 h.g5.c1082 b63 b41 (neg2 b74)
  have b37 : v 37 := u4x0 h.g5.c1072 b40 b41 b61
  exact u3x3 (d1784 v h) (neg2 b37) (neg2 b38) (neg2 b5)

theorem d3025 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 45 ∨ v 33 ∨ ¬ v 5 ∨ v 63 ∨ v 61 ∨ ¬ v 13 ∨ v 7 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b44 : ¬ v 44 := u5x0 (d3018 v h) (neg2 b5) b63 (neg2 b13) b48
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b88 : ¬ v 88 := u5x2 (d2903 v h) b45 b75 b63 b48
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b65 : v 65 := u4x3 h.g6.c1189 b45 b63 b48
  have b47 : v 47 := u4x1 h.g6.c1180 b44 b48 b61
  have b35 : v 35 := u11x3 (d3019 v h) b31 (neg2 b89) (neg2 b65) (neg2 b47) b75 (neg2 b5) b63 b61 b7 b48
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b30 : ¬ v 30 := u3x1 (d1782 v h) (neg2 b13) (neg2 b35)
  exact u4x4 (d2979 v h) b30 b71 b61 b33

theorem d3026 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 72 ∨ ¬ v 14 ∨ ¬ v 49 ∨ v 66 ∨ ¬ v 47 ∨ ¬ v 92 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b42 : v 42 := u5x1 (d2396 v h) b39 b66 b72 (neg2 b92)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  exact u6x6 (d2968 v h) (neg2 b42) (neg2 b14) (neg2 b73) (neg2 b49) (neg2 b47) b62

theorem d3027 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 92 ∨ ¬ v 68 ∨ ¬ v 13 ∨ v 7 ∨ v 62 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b33 : ¬ v 33 := u10x0 (d3024 v h) (neg2 b5) b63 (neg2 b92) (neg2 b68) (neg2 b13) b7 b62 b8 b48
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b44 : ¬ v 44 := u5x0 (d3018 v h) (neg2 b5) b63 (neg2 b13) b48
  have b47 : v 47 := u4x1 h.g6.c1180 b44 b48 b61
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b45 : ¬ v 45 := u4x2 h.g0.c120 (neg2 b5) (neg2 b13) (neg2 b49)
  have b88 : ¬ v 88 := u5x2 (d2903 v h) b45 b75 b63 b48
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b31 : v 31 := u9x0 (d3025 v h) b45 b33 (neg2 b5) b63 b61 (neg2 b13) b7 b48
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  have b59 : v 59 := u5x2 (d2638 v h) (neg2 b31) (neg2 b24) (neg2 b5) b61
  have b34 : v 34 := u4x2 h.g5.c937 b29 b33 b62
  have b71 : v 71 := u4x1 (d2979 v h) b30 b61 b33
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b78 : v 78 := u13x0 (d2981 v h) b66 (neg2 b14) (neg2 b32) (neg2 b31) b61 (neg2 b92) (neg2 b49) (neg2 b47) (neg2 b89) (neg2 b13) b63 b62
  have b72 : ¬ v 72 := u2x1 (d1616 v h) (neg2 b78)
  have b39 : v 39 := u8x0 (d3026 v h) b72 (neg2 b14) (neg2 b49) b66 (neg2 b47) (neg2 b92) b62
  have b41 : ¬ v 41 := u4x3 h.g2.c479 (neg2 b32) (neg2 b34) (neg2 b39)
  have b38 : ¬ v 38 := u4x2 h.g2.c474 (neg2 b31) (neg2 b32) (neg2 b39)
  have b74 : ¬ v 74 := u3x1 h.g7.c1417 (neg2 b89) b38
  have b42 : v 42 := u4x3 h.g5.c1083 b38 b63 b41
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  exact u6x6 (d2968 v h) (neg2 b42) (neg2 b14) (neg2 b73) (neg2 b49) (neg2 b47) b62

theorem d3028 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 14 ∨ ¬ v 46 ∨ ¬ v 45 ∨ v 33 ∨ ¬ v 5 ∨ v 63 ∨ v 61 ∨ ¬ v 92 ∨ ¬ v 13 ∨ v 7 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b44 : ¬ v 44 := u5x0 (d3018 v h) (neg2 b5) b63 (neg2 b13) b48
  have b47 : v 47 := u4x1 h.g6.c1180 b44 b48 b61
  have b71 : ¬ v 71 := u5x0 (d1598 v h) (neg2 b45) (neg2 b89) (neg2 b46) (neg2 b92)
  have b29 : ¬ v 29 := u9x8 (d2155 v h) b7 (neg2 b92) (neg2 b14) b61 b48 (neg2 b47) (neg2 b5) (neg2 b89)
  have b30 : v 30 := u4x0 (d2979 v h) b71 b61 b33
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b35 : ¬ v 35 := u3x2 (d1782 v h) (neg2 b13) (neg2 b30)
  exact u5x5 (d1998 v h) b31 (neg2 b89) b35 b69 b63

theorem d3029 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 92 ∨ ¬ v 68 ∨ ¬ v 13 ∨ v 7 ∨ v 62 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b33 : ¬ v 33 := u10x0 (d3024 v h) (neg2 b5) b63 (neg2 b92) (neg2 b68) (neg2 b13) b7 b62 b8 b48
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b44 : ¬ v 44 := u5x0 (d3018 v h) (neg2 b5) b63 (neg2 b13) b48
  have b47 : v 47 := u4x1 h.g6.c1180 b44 b48 b61
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b49 : ¬ v 49 := u11x0 (d3027 v h) b66 (neg2 b5) b63 (neg2 b92) (neg2 b68) (neg2 b13) b7 b62 b8 b48
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b67 : ¬ v 67 := u7x0 (d2904 v h) (neg2 b45) b61 (neg2 b68) b63 (neg2 b5) b48
  have b14 : v 14 := u3x1 (d1866 v h) b67 b8
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b14)
  have b89 : ¬ v 89 := u12x0 (d3028 v h) (neg2 b14) (neg2 b46) (neg2 b45) b33 (neg2 b5) b63 b61 (neg2 b92) (neg2 b13) b7 b48
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b39 : v 39 := u8x0 (d1631 v h) (neg2 b13) (neg2 b14) b67 (neg2 b5) (neg2 b88) (neg2 b92) b66
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b40 : ¬ v 40 := u4x1 h.g3.c541 (neg2 b39) (neg2 b46) (neg2 b47)
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b37 : v 37 := u4x0 h.g5.c1066 b40 b59 b61
  have b35 : ¬ v 35 := u3x2 (d1782 v h) (neg2 b13) (neg2 b30)
  have b32 : ¬ v 32 := u4x1 h.g2.c470 (neg2 b30) (neg2 b37) (neg2 b39)
  exact u4x4 h.g5.c996 b32 b66 b67 b35

theorem d3030 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 63 ∨ ¬ v 92 ∨ ¬ v 68 ∨ ¬ v 13 ∨ v 7 ∨ v 62 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b33 : ¬ v 33 := u10x0 (d3024 v h) (neg2 b5) b63 (neg2 b92) (neg2 b68) (neg2 b13) b7 b62 b8 b48
  have b66 : v 66 := u10x0 (d3029 v h) (neg2 b5) b63 (neg2 b92) (neg2 b68) (neg2 b13) b7 b62 b8 b48
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b34 : v 34 := u4x2 h.g5.c937 b29 b33 b62
  have b89 : ¬ v 89 := u3x0 h.g7.c1415 (neg2 b68) b24
  have b67 : ¬ v 67 := u4x2 h.g4.c890 b24 b63 (neg2 b68)
  have b27 : v 27 := u4x2 h.g5.c902 b24 (neg2 b66) (neg2 b68)
  have b30 : ¬ v 30 := u4x2 h.g1.c388 (neg2 b23) (neg2 b27) (neg2 b34)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b14 : v 14 := u3x1 (d1866 v h) b67 b8
  have b59 : v 59 := u4x2 h.g5.c958 b30 b33 b61
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b14)
  exact u3x3 h.g7.c1406 (neg2 b88) (neg2 b59) b6

theorem d3031 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 31 ∨ ¬ v 44 ∨ v 47 ∨ ¬ v 89 ∨ v 5 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b69 : v 69 := u5x3 (d1998 v h) b31 (neg2 b89) b35 b63
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  exact u6x6 (d2312 v h) (neg2 b30) (neg2 b29) (neg2 b34) b47 (neg2 b44) b5

theorem d3032 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 44 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b37 : v 37 := u2x1 (d1882 v h) (neg2 b72)
  exact u4x4 h.g3.c526 (neg2 b36) (neg2 b37) (neg2 b43) (neg2 b44)

theorem d3033 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 35 ∨ v 72 ∨ ¬ v 45 ∨ ¬ v 46 ∨ v 66 ∨ ¬ v 33 ∨ ¬ v 89 ∨ v 63 ∨ ¬ v 92 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b39 : v 39 := u8x1 (d2988 v h) b72 (neg2 b14) (neg2 b35) b66 (neg2 b33) (neg2 b92) b62
  have b38 : ¬ v 38 := u4x0 h.g3.c537 (neg2 b39) (neg2 b45) (neg2 b46)
  have b74 : ¬ v 74 := u3x1 h.g7.c1417 (neg2 b89) b38
  have b73 : ¬ v 73 := u7x0 (d3022 v h) b38 (neg2 b35) (neg2 b14) (neg2 b33) b63 b62
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d3034 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 72 ∨ ¬ v 45 ∨ ¬ v 46 ∨ v 66 ∨ ¬ v 44 ∨ ¬ v 33 ∨ ¬ v 89 ∨ ¬ v 65 ∨ v 63 ∨ ¬ v 92 ∨ ¬ v 68 ∨ ¬ v 13 ∨ v 62 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b23 : ¬ v 23 := u4x0 h.g2.c427 (neg2 b24) (neg2 b44) (neg2 b45)
  have b71 : ¬ v 71 := u5x0 (d1598 v h) (neg2 b45) (neg2 b89) (neg2 b46) (neg2 b92)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b16 : ¬ v 16 := u4x0 h.g1.c344 (neg2 b18) (neg2 b44) (neg2 b46)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b30 : ¬ v 30 := u3x1 (d1782 v h) (neg2 b13) (neg2 b35)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b14 : ¬ v 14 := u11x0 (d3033 v h) (neg2 b35) b72 (neg2 b45) (neg2 b46) b66 (neg2 b33) (neg2 b89) b63 (neg2 b92) b62
  have b67 : v 67 := u3x0 (d1866 v h) b14 b8
  have b59 : ¬ v 59 := u3x0 (d1869 v h) b14 b8
  have b26 : v 26 := u4x1 h.g4.c881 b23 (neg2 b67) (neg2 b68)
  have b19 : v 19 := u4x1 h.g4.c797 b16 b59 (neg2 b65)
  have b38 : ¬ v 38 := u7x0 (d2482 v h) (neg2 b26) b59 (neg2 b24) b61 (neg2 b45) (neg2 b44)
  have b74 : ¬ v 74 := u3x1 h.g7.c1417 (neg2 b89) b38
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b42 : v 42 := u4x3 h.g5.c1080 b38 b63 (neg2 b73)
  have b40 : ¬ v 40 := u7x2 (d1638 v h) (neg2 b33) (neg2 b70) (neg2 b42) (neg2 b19) (neg2 b18) b66
  have b37 : ¬ v 37 := u3x0 (d1788 v h) (neg2 b42) (neg2 b13)
  exact u4x4 h.g5.c1066 b37 b40 b59 b61

theorem d3035 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 33 ∨ ¬ v 89 ∨ ¬ v 65 ∨ v 5 ∨ v 63 ∨ ¬ v 92 ∨ ¬ v 68 ∨ ¬ v 13 ∨ v 62 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b43 : v 43 := u4x0 h.g6.c1153 b47 b48 b62
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  have b49 : ¬ v 49 := u3x2 (d1794 v h) (neg2 b44) (neg2 b13)
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b46 : v 46 := u4x0 h.g6.c1236 b47 b48 b49
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b23 : ¬ v 23 := u4x0 h.g2.c427 (neg2 b24) (neg2 b44) (neg2 b45)
  have b72 : ¬ v 72 := u3x0 (d3032 v h) (neg2 b44) (neg2 b43)
  have b35 : ¬ v 35 := u15x0 (d3034 v h) b72 (neg2 b45) (neg2 b46) b66 (neg2 b44) (neg2 b33) (neg2 b89) (neg2 b65) b63 (neg2 b92) (neg2 b68) (neg2 b13) b62 b8
  have b31 : v 31 := u7x1 (d3031 v h) b35 (neg2 b44) b47 (neg2 b89) b5 b63
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b32 : ¬ v 32 := u4x1 h.g2.c495 (neg2 b31) (neg2 b45) (neg2 b46)
  have b67 : ¬ v 67 := u4x2 h.g4.c881 b23 b26 (neg2 b68)
  exact u4x4 h.g5.c996 b32 b66 b67 b35

theorem d3036 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 31 ∨ v 66 ∨ ¬ v 47 ∨ ¬ v 33 ∨ ¬ v 89 ∨ ¬ v 65 ∨ v 63 ∨ ¬ v 92 ∨ ¬ v 13 ∨ v 62 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b64 : v 64 := u4x2 h.g5.c969 b31 b63 b35
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b69 : v 69 := u5x3 (d1998 v h) b31 (neg2 b89) b35 b63
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b72 : ¬ v 72 := u3x0 (d2150 v h) (neg2 b30) (neg2 b29)
  have b19 : v 19 := u6x0 (d2148 v h) (neg2 b30) (neg2 b64) b61 (neg2 b65) (neg2 b29)
  have b12 : ¬ v 12 := u3x1 (d1817 v h) (neg2 b34) (neg2 b29)
  have b52 : v 52 := u7x0 (d2096 v h) (neg2 b49) b63 (neg2 b47) b62 (neg2 b89) b50
  have b46 : ¬ v 46 := u4x2 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b47)
  have b79 : ¬ v 79 := u7x0 (d2159 v h) b62 (neg2 b49) (neg2 b18) (neg2 b19) (neg2 b47) (neg2 b29)
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b39 : v 39 := u10x0 (d2982 v h) b72 b66 (neg2 b14) b61 (neg2 b92) b46 (neg2 b13) b62 b48
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b53 : v 53 := u3x2 h.g8.c1444 (neg2 b92) (neg2 b80)
  have b54 : ¬ v 54 := u4x3 h.g1.c373 (neg2 b18) (neg2 b19) (neg2 b53)
  have b38 : ¬ v 38 := u4x0 h.g3.c558 (neg2 b39) (neg2 b52) (neg2 b53)
  have b55 : v 55 := u4x2 h.g6.c1261 b50 b54 b62
  have b41 : ¬ v 41 := u4x1 h.g3.c563 (neg2 b39) (neg2 b53) (neg2 b55)
  have b36 : v 36 := u12x0 (d2138 v h) (neg2 b53) (neg2 b55) (neg2 b13) b61 b62 (neg2 b19) b46 (neg2 b18) (neg2 b92) b48 b66
  have b42 : v 42 := u4x3 h.g5.c1083 b38 b63 b41
  exact u3x3 (d1824 v h) (neg2 b36) (neg2 b42) (neg2 b14)

theorem d3037 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 19 ∨ v 31 ∨ ¬ v 89 ∨ ¬ v 65 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b64 : v 64 := u4x2 h.g5.c969 b31 b63 b35
  have b69 : v 69 := u5x3 (d1998 v h) b31 (neg2 b89) b35 b63
  have b16 : v 16 := u4x0 h.g4.c800 b19 (neg2 b64) (neg2 b65)
  have b15 : v 15 := u4x0 h.g4.c773 b19 (neg2 b64) (neg2 b65)
  exact u3x3 (d1682 v h) (neg2 b69) (neg2 b16) (neg2 b15)

theorem d3038 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 35 ∨ ¬ v 46 ∨ ¬ v 45 ∨ v 66 ∨ ¬ v 47 ∨ ¬ v 33 ∨ ¬ v 89 ∨ v 63 ∨ ¬ v 92 ∨ v 7 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b72 : v 72 := u11x2 (d3033 v h) (neg2 b14) (neg2 b35) (neg2 b45) (neg2 b46) b66 (neg2 b33) (neg2 b89) b63 (neg2 b92) b62
  have b78 : ¬ v 78 := u2x0 (d1616 v h) (neg2 b72)
  have b54 : ¬ v 54 := u8x0 (d2008 v h) (neg2 b45) (neg2 b47) (neg2 b33) (neg2 b89) (neg2 b35) b63 b78
  have b52 : v 52 := u7x0 (d2996 v h) b54 b78 (neg2 b14) (neg2 b89) b63 b62
  have b53 : ¬ v 53 := u4x3 h.g3.c579 (neg2 b45) (neg2 b46) (neg2 b52)
  have b56 : v 56 := u5x1 (d2415 v h) b53 b78 b66 (neg2 b92)
  have b50 : v 50 := u5x3 (d2342 v h) (neg2 b92) b7 b53 b54
  exact u3x3 (d1836 v h) (neg2 b56) (neg2 b14) (neg2 b50)

theorem d3039 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 66 ∨ ¬ v 33 ∨ ¬ v 89 ∨ ¬ v 65 ∨ v 63 ∨ ¬ v 92 ∨ ¬ v 68 ∨ ¬ v 13 ∨ v 7 ∨ v 62 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b5 : ¬ v 5 := u9x0 (d3030 v h) b63 (neg2 b92) (neg2 b68) (neg2 b13) b7 b62 b8 b48
  have b47 : v 47 := u12x0 (d3035 v h) (neg2 b33) (neg2 b89) (neg2 b65) b5 b63 (neg2 b92) (neg2 b68) (neg2 b13) b62 b8 b48
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b49 : ¬ v 49 := u13x0 (d3036 v h) b31 b66 (neg2 b47) (neg2 b33) (neg2 b89) (neg2 b65) b63 (neg2 b92) (neg2 b13) b62 b8 b48
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b26 : ¬ v 26 := u4x1 h.g2.c433 (neg2 b24) (neg2 b45) (neg2 b47)
  have b19 : ¬ v 19 := u4x1 h.g1.c352 (neg2 b18) (neg2 b46) (neg2 b47)
  have b35 : v 35 := u6x0 (d3037 v h) b19 b31 (neg2 b89) (neg2 b65) b63
  have b14 : ¬ v 14 := u12x0 (d3038 v h) (neg2 b35) (neg2 b46) (neg2 b45) b66 (neg2 b47) (neg2 b33) (neg2 b89) b63 (neg2 b92) b7 b62
  have b67 : v 67 := u3x0 (d1866 v h) b14 b8
  have b59 : ¬ v 59 := u3x0 (d1869 v h) b14 b8
  have b23 : v 23 := u4x0 h.g4.c881 b26 (neg2 b67) (neg2 b68)
  have b22 : v 22 := u4x0 h.g4.c854 b26 (neg2 b67) (neg2 b68)
  have b16 : v 16 := u4x0 h.g4.c797 b19 b59 (neg2 b65)
  have b6 : ¬ v 6 := u3x2 (d1808 v h) (neg2 b22) (neg2 b24)
  have b15 : ¬ v 15 := u4x0 h.g1.c274 (neg2 b16) (neg2 b22) (neg2 b23)
  have b64 : v 64 := u3x1 (d1857 v h) b14 b6
  exact u4x4 h.g4.c772 b15 b19 (neg2 b64) b62

theorem d3041 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 35 ∨ v 69 ∨ v 66 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b70 : ¬ v 70 := u4x2 h.g5.c999 b32 b66 b35
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d3042 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 46 ∨ ¬ v 32 ∨ ¬ v 49 ∨ ¬ v 31 ∨ v 66 ∨ ¬ v 47 ∨ ¬ v 89 ∨ v 63 ∨ v 61 ∨ ¬ v 92 ∨ ¬ v 13 ∨ v 62 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b78 : v 78 := u13x0 (d2981 v h) b66 (neg2 b14) (neg2 b32) (neg2 b31) b61 (neg2 b92) (neg2 b49) (neg2 b47) (neg2 b89) (neg2 b13) b63 b62
  have b39 : v 39 := u15x1 (d2984 v h) b66 (neg2 b14) (neg2 b32) (neg2 b31) b61 (neg2 b92) b46 (neg2 b49) (neg2 b47) (neg2 b89) (neg2 b13) b63 b62 b48
  have b38 : ¬ v 38 := u4x2 h.g2.c474 (neg2 b31) (neg2 b32) (neg2 b39)
  have b72 : ¬ v 72 := u2x1 (d1616 v h) (neg2 b78)
  have b74 : ¬ v 74 := u3x1 h.g7.c1417 (neg2 b89) b38
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b42 : ¬ v 42 := u6x0 (d2968 v h) (neg2 b14) (neg2 b73) (neg2 b49) (neg2 b47) b62
  exact u4x4 h.g5.c1080 b38 b63 (neg2 b73) b42

theorem d3043 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 33 ∨ ¬ v 89 ∨ ¬ v 65 ∨ v 63 ∨ ¬ v 92 ∨ ¬ v 68 ∨ ¬ v 13 ∨ v 7 ∨ v 62 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b5 : ¬ v 5 := u9x0 (d3030 v h) b63 (neg2 b92) (neg2 b68) (neg2 b13) b7 b62 b8 b48
  have b47 : v 47 := u12x0 (d3035 v h) (neg2 b33) (neg2 b89) (neg2 b65) b5 b63 (neg2 b92) (neg2 b68) (neg2 b13) b62 b8 b48
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b31 : v 31 := u13x0 (d3039 v h) b66 (neg2 b33) (neg2 b89) (neg2 b65) b63 (neg2 b92) (neg2 b68) (neg2 b13) b7 b62 b8 b48
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b45 : ¬ v 45 := u4x2 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b47)
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b49 : v 49 := u4x3 h.g6.c1191 b45 b63 b48
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b32 : v 32 := u5x0 (d3041 v h) b35 b69 b66 (neg2 b92)
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  have b19 : ¬ v 19 := u4x1 h.g1.c310 (neg2 b18) (neg2 b32) (neg2 b33)
  have b14 : ¬ v 14 := u14x0 (d3042 v h) b46 (neg2 b32) (neg2 b49) (neg2 b31) b66 (neg2 b47) (neg2 b89) b63 b61 (neg2 b92) (neg2 b13) b62 b48
  have b67 : v 67 := u3x0 (d1866 v h) b14 b8
  have b59 : ¬ v 59 := u3x0 (d1869 v h) b14 b8
  have b23 : v 23 := u4x0 h.g4.c881 b26 (neg2 b67) (neg2 b68)
  have b22 : v 22 := u4x0 h.g4.c854 b26 (neg2 b67) (neg2 b68)
  have b16 : v 16 := u4x0 h.g4.c797 b19 b59 (neg2 b65)
  have b6 : ¬ v 6 := u3x2 (d1808 v h) (neg2 b22) (neg2 b24)
  have b15 : ¬ v 15 := u4x0 h.g1.c274 (neg2 b16) (neg2 b22) (neg2 b23)
  have b64 : v 64 := u3x1 (d1857 v h) b14 b6
  exact u4x4 h.g4.c772 b15 b19 (neg2 b64) b62

theorem d3044 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 54 ∨ ¬ v 39 ∨ ¬ v 35 ∨ v 78 ∨ v 72 ∨ ¬ v 23 ∨ ¬ v 22 ∨ ¬ v 33 ∨ ¬ v 24 ∨ ¬ v 89 ∨ v 63 ∨ v 61 ∨ ¬ v 92 ∨ v 7 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b52 : v 52 := u7x0 (d2996 v h) b54 b78 (neg2 b14) (neg2 b89) b63 b62
  have b51 : ¬ v 51 := u4x2 h.g2.c448 (neg2 b23) (neg2 b24) (neg2 b52)
  have b50 : ¬ v 50 := u4x2 h.g2.c443 (neg2 b22) (neg2 b24) (neg2 b52)
  have b55 : v 55 := u4x2 h.g7.c1288 b51 b54 b61
  have b53 : v 53 := u5x2 (d2342 v h) (neg2 b92) b7 b50 b54
  have b41 : ¬ v 41 := u4x1 h.g3.c563 (neg2 b39) (neg2 b53) (neg2 b55)
  have b38 : ¬ v 38 := u4x0 h.g3.c558 (neg2 b39) (neg2 b52) (neg2 b53)
  have b74 : ¬ v 74 := u4x3 h.g5.c1082 b38 b63 b41
  have b73 : ¬ v 73 := u7x0 (d3022 v h) b38 (neg2 b35) (neg2 b14) (neg2 b33) b63 b62
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d3045 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 66 ∨ ¬ v 47 ∨ ¬ v 33 ∨ ¬ v 24 ∨ ¬ v 89 ∨ v 63 ∨ ¬ v 92 ∨ ¬ v 13 ∨ v 7 ∨ v 62 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b49 : ¬ v 49 := u4x3 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b47)
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b39 : v 39 := u10x0 (d2993 v h) (neg2 b35) b72 (neg2 b33) b61 (neg2 b92) (neg2 b45) (neg2 b47) (neg2 b13) b63
  have b54 : ¬ v 54 := u8x0 (d2008 v h) (neg2 b45) (neg2 b47) (neg2 b33) (neg2 b89) (neg2 b35) b63 b78
  have b14 : ¬ v 14 := u16x0 (d3044 v h) b54 (neg2 b39) (neg2 b35) b78 b72 (neg2 b23) (neg2 b22) (neg2 b33) (neg2 b24) (neg2 b89) b63 b61 (neg2 b92) b7 b62
  have b59 : ¬ v 59 := u3x0 (d1869 v h) b14 b8
  have b50 : v 50 := u7x6 (d2010 v h) b54 b61 (neg2 b89) (neg2 b24) b59 (neg2 b23)
  have b51 : v 51 := u4x0 h.g6.c1282 b54 b59 b61
  exact u3x3 (d2269 v h) (neg2 b66) (neg2 b50) (neg2 b51)

theorem d3046 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 54 ∨ ¬ v 39 ∨ ¬ v 49 ∨ v 78 ∨ v 72 ∨ ¬ v 23 ∨ ¬ v 22 ∨ ¬ v 47 ∨ ¬ v 24 ∨ ¬ v 89 ∨ v 63 ∨ v 61 ∨ ¬ v 92 ∨ v 7 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b52 : v 52 := u7x0 (d2996 v h) b54 b78 (neg2 b14) (neg2 b89) b63 b62
  have b51 : ¬ v 51 := u4x2 h.g2.c448 (neg2 b23) (neg2 b24) (neg2 b52)
  have b50 : ¬ v 50 := u4x2 h.g2.c443 (neg2 b22) (neg2 b24) (neg2 b52)
  have b55 : v 55 := u4x2 h.g7.c1288 b51 b54 b61
  have b53 : v 53 := u5x2 (d2342 v h) (neg2 b92) b7 b50 b54
  have b41 : ¬ v 41 := u4x1 h.g3.c563 (neg2 b39) (neg2 b53) (neg2 b55)
  have b38 : ¬ v 38 := u4x0 h.g3.c558 (neg2 b39) (neg2 b52) (neg2 b53)
  have b74 : ¬ v 74 := u4x3 h.g5.c1082 b38 b63 b41
  have b42 : v 42 := u4x3 h.g5.c1083 b38 b63 b41
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  exact u6x6 (d2968 v h) (neg2 b42) (neg2 b14) (neg2 b73) (neg2 b49) (neg2 b47) b62

theorem d3047 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 89 ∨ ¬ v 65 ∨ v 63 ∨ ¬ v 92 ∨ ¬ v 68 ∨ ¬ v 13 ∨ v 7 ∨ v 62 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b5 : ¬ v 5 := u9x0 (d3030 v h) b63 (neg2 b92) (neg2 b68) (neg2 b13) b7 b62 b8 b48
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b47 : v 47 := u12x0 (d3035 v h) (neg2 b33) (neg2 b89) (neg2 b65) b5 b63 (neg2 b92) (neg2 b68) (neg2 b13) b62 b8 b48
  have b66 : v 66 := u12x0 (d3043 v h) (neg2 b33) (neg2 b89) (neg2 b65) b63 (neg2 b92) (neg2 b68) (neg2 b13) b7 b62 b8 b48
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b35 : ¬ v 35 := u13x0 (d3045 v h) (neg2 b66) (neg2 b47) (neg2 b33) (neg2 b24) (neg2 b89) b63 (neg2 b92) (neg2 b13) b7 b62 b8 b48
  have b31 : v 31 := u5x0 (d1998 v h) (neg2 b89) b35 b69 b63
  have b45 : ¬ v 45 := u4x2 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b47)
  have b49 : v 49 := u4x3 h.g6.c1191 b45 b63 b48
  have b39 : v 39 := u10x0 (d2972 v h) b72 b61 (neg2 b92) (neg2 b31) (neg2 b33) (neg2 b49) (neg2 b47) (neg2 b13) b63
  have b54 : ¬ v 54 := u8x0 (d2974 v h) b78 (neg2 b31) (neg2 b33) (neg2 b49) (neg2 b47) (neg2 b89) b63
  have b14 : ¬ v 14 := u16x0 (d3046 v h) b54 (neg2 b39) (neg2 b49) b78 b72 (neg2 b23) (neg2 b22) (neg2 b47) (neg2 b24) (neg2 b89) b63 b61 (neg2 b92) b7 b62
  have b59 : ¬ v 59 := u3x0 (d1869 v h) b14 b8
  have b50 : v 50 := u7x6 (d2010 v h) b54 b61 (neg2 b89) (neg2 b24) b59 (neg2 b23)
  have b51 : v 51 := u4x0 h.g6.c1282 b54 b59 b61
  exact u3x3 (d2269 v h) (neg2 b66) (neg2 b50) (neg2 b51)

theorem d3048 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 33 ∨ ¬ v 89 ∨ v 5 ∨ v 63 ∨ v 61 ∨ ¬ v 92 ∨ ¬ v 13 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  have b49 : ¬ v 49 := u3x2 (d1794 v h) (neg2 b44) (neg2 b13)
  have b46 : v 46 := u4x0 h.g6.c1236 b47 b48 b49
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b71 : ¬ v 71 := u5x0 (d1598 v h) (neg2 b45) (neg2 b89) (neg2 b46) (neg2 b92)
  have b30 : v 30 := u4x0 (d2979 v h) b71 b61 b33
  have b31 : ¬ v 31 := u4x1 h.g2.c490 (neg2 b30) (neg2 b44) (neg2 b45)
  have b35 : ¬ v 35 := u3x2 (d1782 v h) (neg2 b13) (neg2 b30)
  exact u7x7 (d3031 v h) b35 b31 (neg2 b44) b47 (neg2 b89) b5 b63

theorem d3049 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 47 ∨ v 33 ∨ ¬ v 89 ∨ ¬ v 65 ∨ v 63 ∨ ¬ v 92 ∨ ¬ v 13 ∨ v 62 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b30 : v 30 := u4x0 (d2979 v h) b71 b61 b33
  have b35 : ¬ v 35 := u3x2 (d1782 v h) (neg2 b13) (neg2 b30)
  have b34 : v 34 := u4x2 h.g5.c993 b31 b33 b35
  have b69 : v 69 := u5x3 (d1998 v h) b31 (neg2 b89) b35 b63
  have b19 : v 19 := u6x1 (d3037 v h) b35 b31 (neg2 b89) (neg2 b65) b63
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b46 : ¬ v 46 := u4x2 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b47)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b72 : ¬ v 72 := u3x0 (d2150 v h) (neg2 b30) (neg2 b29)
  have b12 : ¬ v 12 := u3x1 (d1817 v h) (neg2 b34) (neg2 b29)
  have b49 : v 49 := u4x3 h.g6.c1218 b46 b66 b48
  have b52 : v 52 := u7x0 (d2096 v h) (neg2 b49) b63 (neg2 b47) b62 (neg2 b89) b50
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b79 : ¬ v 79 := u7x0 (d2159 v h) b62 (neg2 b49) (neg2 b18) (neg2 b19) (neg2 b47) (neg2 b29)
  have b39 : v 39 := u8x0 (d3026 v h) b72 (neg2 b14) (neg2 b49) b66 (neg2 b47) (neg2 b92) b62
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b53 : v 53 := u3x2 h.g8.c1444 (neg2 b92) (neg2 b80)
  have b54 : ¬ v 54 := u4x3 h.g1.c373 (neg2 b18) (neg2 b19) (neg2 b53)
  have b38 : ¬ v 38 := u4x0 h.g3.c558 (neg2 b39) (neg2 b52) (neg2 b53)
  have b55 : v 55 := u4x2 h.g6.c1261 b50 b54 b62
  have b41 : ¬ v 41 := u4x1 h.g3.c563 (neg2 b39) (neg2 b53) (neg2 b55)
  have b36 : v 36 := u12x0 (d2138 v h) (neg2 b53) (neg2 b55) (neg2 b13) b61 b62 (neg2 b19) b46 (neg2 b18) (neg2 b92) b48 b66
  have b42 : v 42 := u4x3 h.g5.c1083 b38 b63 b41
  exact u3x3 (d1824 v h) (neg2 b36) (neg2 b42) (neg2 b14)

theorem d3050 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 66 ∨ ¬ v 49 ∨ v 20 ∨ ¬ v 32 ∨ ¬ v 31 ∨ ¬ v 47 ∨ ¬ v 18 ∨ ¬ v 89 ∨ v 63 ∨ v 61 ∨ ¬ v 92 ∨ ¬ v 13 ∨ v 62 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b78 : v 78 := u13x0 (d2981 v h) b66 (neg2 b14) (neg2 b32) (neg2 b31) b61 (neg2 b92) (neg2 b49) (neg2 b47) (neg2 b89) (neg2 b13) b63 b62
  have b46 : v 46 := u14x1 (d3042 v h) (neg2 b14) (neg2 b32) (neg2 b49) (neg2 b31) b66 (neg2 b47) (neg2 b89) b63 b61 (neg2 b92) (neg2 b13) b62 b48
  have b50 : v 50 := u2x1 (d1878 v h) (neg2 b78)
  have b51 : v 51 := u2x1 (d1884 v h) (neg2 b78)
  have b19 : ¬ v 19 := u4x1 h.g1.c352 (neg2 b18) (neg2 b46) (neg2 b47)
  have b16 : v 16 := u4x0 h.g4.c802 b19 b20 b61
  have b15 : v 15 := u4x0 h.g4.c775 b19 b20 b62
  exact u4x4 h.g1.c358 (neg2 b15) (neg2 b16) (neg2 b50) (neg2 b51)

theorem d3051 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 49 ∨ ¬ v 31 ∨ ¬ v 47 ∨ v 33 ∨ ¬ v 89 ∨ v 63 ∨ v 61 ∨ ¬ v 68 ∨ ¬ v 13 ∨ v 62 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b34 : v 34 := u4x2 h.g5.c937 b29 b33 b62
  have b27 : ¬ v 27 := u4x1 h.g1.c392 (neg2 b24) (neg2 b31) (neg2 b34)
  have b59 : ¬ v 59 := u3x0 (d1869 v h) b14 b8
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b23 : ¬ v 23 := u4x0 h.g1.c385 (neg2 b24) (neg2 b30) (neg2 b31)
  have b26 : v 26 := u4x1 h.g4.c884 b23 b27 (neg2 b68)
  have b52 : ¬ v 52 := u7x0 (d2076 v h) (neg2 b26) (neg2 b30) b59 (neg2 b24) b61 (neg2 b31)
  have b50 : v 50 := u7x6 (d2096 v h) b52 (neg2 b49) b63 (neg2 b47) b62 (neg2 b89)
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b56 : v 56 := u4x3 h.g7.c1299 b52 b63 b55
  have b54 : ¬ v 54 := u4x2 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b56)
  have b51 : ¬ v 51 := u3x1 (d1800 v h) (neg2 b13) (neg2 b56)
  exact u4x4 h.g6.c1282 b51 b54 b59 b61

theorem d3052 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 52 ∨ v 72 ∨ ¬ v 22 ∨ ¬ v 14 ∨ ¬ v 49 ∨ ¬ v 32 ∨ ¬ v 31 ∨ ¬ v 47 ∨ ¬ v 24 ∨ v 63 ∨ ¬ v 92 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b42 : ¬ v 42 := u6x0 (d2968 v h) (neg2 b14) (neg2 b73) (neg2 b49) (neg2 b47) b62
  have b38 : v 38 := u4x0 h.g5.c1080 b63 (neg2 b73) b42
  have b40 : v 40 := u4x1 h.g6.c1125 b39 (neg2 b73) b42
  exact u9x9 (d2985 v h) (neg2 b52) (neg2 b38) (neg2 b40) (neg2 b22) (neg2 b32) (neg2 b31) (neg2 b24) (neg2 b92) b62

theorem d3053 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 31 ∨ ¬ v 47 ∨ v 33 ∨ ¬ v 18 ∨ ¬ v 89 ∨ v 63 ∨ ¬ v 92 ∨ ¬ v 68 ∨ ¬ v 13 ∨ v 62 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b34 : v 34 := u4x2 h.g5.c937 b29 b33 b62
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b70 : ¬ v 70 := u4x2 h.g5.c934 b29 b33 b62
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b20 : ¬ v 20 := u4x1 h.g1.c311 (neg2 b18) (neg2 b32) (neg2 b34)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b14 : v 14 := u12x0 (d3051 v h) (neg2 b49) (neg2 b31) (neg2 b47) b33 (neg2 b89) b63 b61 (neg2 b68) (neg2 b13) b62 b8
  have b66 : v 66 := u15x1 (d3050 v h) (neg2 b14) (neg2 b49) b20 (neg2 b32) (neg2 b31) (neg2 b47) (neg2 b18) (neg2 b89) b63 b61 (neg2 b92) (neg2 b13) b62 b48
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b52 : v 52 := u8x0 (d2975 v h) b78 (neg2 b14) (neg2 b49) (neg2 b47) (neg2 b89) b63 b62
  have b39 : v 39 := u13x0 (d3052 v h) (neg2 b52) b72 (neg2 b22) (neg2 b14) (neg2 b49) (neg2 b32) (neg2 b31) (neg2 b47) (neg2 b24) b63 (neg2 b92) b62
  have b41 : ¬ v 41 := u4x3 h.g2.c479 (neg2 b32) (neg2 b34) (neg2 b39)
  have b38 : ¬ v 38 := u4x2 h.g2.c474 (neg2 b31) (neg2 b32) (neg2 b39)
  have b74 : ¬ v 74 := u4x3 h.g5.c1082 b38 b63 b41
  have b42 : v 42 := u4x3 h.g5.c1083 b38 b63 b41
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  exact u6x6 (d2968 v h) (neg2 b42) (neg2 b14) (neg2 b73) (neg2 b49) (neg2 b47) b62

theorem d3054 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 22 ∨ ¬ v 45 ∨ ¬ v 32 ∨ ¬ v 34 ∨ ¬ v 47 ∨ ¬ v 24 ∨ ¬ v 92 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b50 : ¬ v 50 := u4x2 h.g2.c443 (neg2 b22) (neg2 b24) (neg2 b52)
  have b54 : ¬ v 54 := u4x3 h.g3.c580 (neg2 b45) (neg2 b47) (neg2 b52)
  exact u6x6 (d2368 v h) b50 b7 (neg2 b92) b54 (neg2 b34) (neg2 b32)

theorem d3055 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 52 ∨ ¬ v 14 ∨ v 78 ∨ v 72 ∨ ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 89 ∨ v 63 ∨ v 61 ∨ ¬ v 92 ∨ ¬ v 13 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b42 : v 42 := u6x0 (d2992 v h) (neg2 b73) b39 (neg2 b45) (neg2 b47) b63
  have b37 : ¬ v 37 := u3x0 (d1788 v h) (neg2 b42) (neg2 b13)
  have b40 : ¬ v 40 := u8x1 (d3001 v h) b52 (neg2 b42) (neg2 b14) b78 (neg2 b89) b63 b62
  exact u4x4 h.g5.c1069 b37 b40 (neg2 b73) b61

theorem d3056 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 8 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b7 : ¬ v 7 := u4x0 (d3017 v h) b8 b48 (neg2 b60)
  have b91 : ¬ v 91 := u3x0 h.g8.c1430 (neg2 b60) b7
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b68 : v 68 := u3x1 (d1849 v h) (neg2 b60) b7
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u4x0 (d2952 v h) b8 b48 (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b5 : ¬ v 5 := u9x0 (d3030 v h) b63 (neg2 b92) (neg2 b68) (neg2 b13) b7 b62 b8 b48
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b33 : ¬ v 33 := u11x0 (d3047 v h) (neg2 b89) (neg2 b65) b63 (neg2 b92) (neg2 b68) (neg2 b13) b7 b62 b8 b48
  have b47 : v 47 := u9x0 (d3048 v h) b33 (neg2 b89) b5 b63 b61 (neg2 b92) (neg2 b13) b48
  have b31 : v 31 := u11x0 (d3049 v h) (neg2 b47) b33 (neg2 b89) (neg2 b65) b63 (neg2 b92) (neg2 b13) b62 b8 b48
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b70 : ¬ v 70 := u4x2 h.g5.c934 b29 b33 b62
  have b34 : v 34 := u4x2 h.g5.c937 b29 b33 b62
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b27 : ¬ v 27 := u4x1 h.g1.c392 (neg2 b24) (neg2 b31) (neg2 b34)
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b49 : ¬ v 49 := u13x0 (d3053 v h) (neg2 b31) (neg2 b47) b33 (neg2 b18) (neg2 b89) b63 (neg2 b92) (neg2 b68) (neg2 b13) b62 b8 b48
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b26 : ¬ v 26 := u4x1 h.g2.c433 (neg2 b24) (neg2 b45) (neg2 b47)
  have b46 : ¬ v 46 := u5x3 (d1598 v h) (neg2 b71) (neg2 b45) (neg2 b89) (neg2 b92)
  have b22 : v 22 := u4x0 h.g4.c857 b26 b27 (neg2 b68)
  have b23 : v 23 := u4x0 h.g4.c884 b26 b27 (neg2 b68)
  have b66 : v 66 := u4x1 h.g6.c1218 b46 b48 b49
  have b30 : ¬ v 30 := u4x2 h.g1.c385 (neg2 b23) (neg2 b24) (neg2 b31)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b59 : v 59 := u4x2 h.g5.c958 b30 b33 b61
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b52 : ¬ v 52 := u9x0 (d3054 v h) (neg2 b22) (neg2 b45) (neg2 b32) (neg2 b34) (neg2 b47) (neg2 b24) (neg2 b92) b7
  have b39 : v 39 := u13x0 (d3055 v h) b52 (neg2 b14) b78 b72 (neg2 b45) (neg2 b47) (neg2 b89) b63 b61 (neg2 b92) (neg2 b13) b62
  have b41 : ¬ v 41 := u4x3 h.g2.c479 (neg2 b32) (neg2 b34) (neg2 b39)
  have b38 : ¬ v 38 := u4x2 h.g2.c474 (neg2 b31) (neg2 b32) (neg2 b39)
  have b74 : ¬ v 74 := u4x3 h.g5.c1082 b38 b63 b41
  have b42 : v 42 := u4x3 h.g5.c1083 b38 b63 b41
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b37 : ¬ v 37 := u3x0 (d1788 v h) (neg2 b42) (neg2 b13)
  have b40 : ¬ v 40 := u8x1 (d3001 v h) b52 (neg2 b42) (neg2 b14) b78 (neg2 b89) b63 b62
  exact u4x4 h.g5.c1069 b37 b40 (neg2 b73) b61

theorem d3057 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 16 ∨ ¬ v 15 ∨ v 61 ∨ v 62 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u4x0 h.g6.c1153 b47 b48 b62
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  exact u4x4 h.g1.c337 (neg2 b15) (neg2 b16) (neg2 b43) (neg2 b44)

theorem d3058 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 78 ∨ ¬ v 32 ∨ ¬ v 49 ∨ ¬ v 33 ∨ ¬ v 47 ∨ v 66 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b56 : ¬ v 56 := u4x3 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b54)
  have b53 : ¬ v 53 := u4x2 h.g3.c520 (neg2 b32) (neg2 b33) (neg2 b54)
  exact u5x5 (d2415 v h) b53 b56 b78 b66 (neg2 b92)

theorem d3059 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 54 ∨ v 78 ∨ ¬ v 63 ∨ v 61 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b50 : v 50 := u4x0 (d1595 v h) b62 b80 b54
  have b51 : v 51 := u4x0 h.g7.c1285 b54 (neg2 b79) b61
  exact u3x3 (d2263 v h) (neg2 b63) (neg2 b50) (neg2 b51)

theorem d3060 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 89 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b52 : v 52 := u3x2 h.g7.c1419 (neg2 b89) (neg2 b80)
  have b53 : v 53 := u3x2 h.g8.c1444 (neg2 b92) (neg2 b80)
  exact u4x4 h.g3.c558 (neg2 b38) (neg2 b39) (neg2 b52) (neg2 b53)

theorem d3061 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 80 ∨ ¬ v 49 ∨ ¬ v 33 ∨ ¬ v 47 ∨ ¬ v 63 ∨ v 61 ∨ ¬ v 92 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b32 : v 32 := u4x0 (d2932 v h) b35 (neg2 b92) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b54 : ¬ v 54 := u8x0 (d3058 v h) b78 (neg2 b32) (neg2 b49) (neg2 b33) (neg2 b47) b66 (neg2 b92)
  exact u6x6 (d3059 v h) b80 b54 b78 (neg2 b63) b61 b62

theorem d3062 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b50 : v 50 := u2x1 (d1878 v h) (neg2 b78)
  have b51 : v 51 := u2x1 (d1884 v h) (neg2 b78)
  exact u3x3 (d2263 v h) (neg2 b63) (neg2 b50) (neg2 b51)

theorem d3063 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 89 ∨ ¬ v 33 ∨ ¬ v 5 ∨ ¬ v 47 ∨ ¬ v 63 ∨ ¬ v 92 ∨ v 62 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b80 : v 80 := u9x1 (d3061 v h) b78 (neg2 b49) (neg2 b33) (neg2 b47) (neg2 b63) b61 (neg2 b92) b62
  have b32 : v 32 := u4x0 (d2932 v h) b35 (neg2 b92) (neg2 b63)
  have b52 : v 52 := u3x2 h.g7.c1419 (neg2 b89) (neg2 b80)
  have b53 : v 53 := u3x2 h.g8.c1444 (neg2 b92) (neg2 b80)
  have b54 : ¬ v 54 := u8x0 (d3058 v h) b78 (neg2 b32) (neg2 b49) (neg2 b33) (neg2 b47) b66 (neg2 b92)
  have b51 : ¬ v 51 := u3x2 (d1796 v h) (neg2 b5) (neg2 b52)
  have b59 : v 59 := u4x2 h.g6.c1282 b51 b54 b61
  have b55 : v 55 := u4x2 h.g7.c1288 b51 b54 b61
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b39 : v 39 := u8x0 (d3026 v h) b72 (neg2 b14) (neg2 b49) b66 (neg2 b47) (neg2 b92) b62
  have b40 : ¬ v 40 := u4x3 h.g2.c478 (neg2 b32) (neg2 b33) (neg2 b39)
  have b36 : ¬ v 36 := u4x2 h.g1.c318 (neg2 b15) (neg2 b18) (neg2 b39)
  exact u6x6 (d2137 v h) b40 b36 (neg2 b53) (neg2 b55) b62 (neg2 b92)

theorem d3064 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 35 ∨ ¬ v 46 ∨ ¬ v 33 ∨ v 78 ∨ ¬ v 47 ∨ v 66 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b53 : ¬ v 53 := u4x2 h.g3.c583 (neg2 b46) (neg2 b47) (neg2 b54)
  have b56 : ¬ v 56 := u4x3 h.g3.c524 (neg2 b33) (neg2 b35) (neg2 b54)
  exact u5x5 (d2415 v h) b53 b56 b78 b66 (neg2 b92)

theorem d3065 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 33 ∨ ¬ v 5 ∨ ¬ v 63 ∨ ¬ v 92 ∨ v 62 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b47 : v 47 := u6x0 (d3057 v h) (neg2 b16) (neg2 b15) b61 b62 b48
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b49 : ¬ v 49 := u9x0 (d3063 v h) (neg2 b89) (neg2 b33) (neg2 b5) (neg2 b47) (neg2 b63) (neg2 b92) b62 b8
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b32 : ¬ v 32 := u4x0 h.g2.c499 (neg2 b33) (neg2 b46) (neg2 b47)
  have b35 : v 35 := u4x1 (d2932 v h) b32 (neg2 b92) (neg2 b63)
  have b54 : ¬ v 54 := u8x0 (d3064 v h) (neg2 b35) (neg2 b46) (neg2 b33) b78 (neg2 b47) b66 (neg2 b92)
  have b80 : v 80 := u6x0 (d3059 v h) b54 b78 (neg2 b63) b61 b62
  have b52 : v 52 := u3x2 h.g7.c1419 (neg2 b89) (neg2 b80)
  have b53 : v 53 := u3x2 h.g8.c1444 (neg2 b92) (neg2 b80)
  have b51 : ¬ v 51 := u3x2 (d1796 v h) (neg2 b5) (neg2 b52)
  have b59 : v 59 := u4x2 h.g6.c1282 b51 b54 b61
  have b55 : v 55 := u4x2 h.g7.c1288 b51 b54 b61
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b39 : v 39 := u8x1 (d2988 v h) b72 (neg2 b14) (neg2 b35) b66 (neg2 b33) (neg2 b92) b62
  have b36 : ¬ v 36 := u4x2 h.g1.c318 (neg2 b15) (neg2 b18) (neg2 b39)
  have b40 : ¬ v 40 := u4x1 h.g3.c541 (neg2 b39) (neg2 b46) (neg2 b47)
  have b41 : ¬ v 41 := u4x1 h.g3.c563 (neg2 b39) (neg2 b53) (neg2 b55)
  exact u4x4 h.g5.c1045 b36 b40 b41 b62

theorem d3066 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 89 ∨ ¬ v 33 ∨ ¬ v 5 ∨ ¬ v 47 ∨ ¬ v 63 ∨ ¬ v 92 ∨ ¬ v 13 ∨ v 62 ∨ v 8 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b21 : ¬ v 21 := u3x1 (d1770 v h) (neg2 b13) (neg2 b16)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b45 : ¬ v 45 := u4x2 h.g0.c120 (neg2 b5) (neg2 b13) (neg2 b49)
  have b80 : v 80 := u9x1 (d3061 v h) b78 (neg2 b49) (neg2 b33) (neg2 b47) (neg2 b63) b61 (neg2 b92) b62
  have b32 : v 32 := u4x0 (d2932 v h) b35 (neg2 b92) (neg2 b63)
  have b53 : v 53 := u3x2 h.g8.c1444 (neg2 b92) (neg2 b80)
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  have b54 : ¬ v 54 := u8x0 (d3058 v h) b78 (neg2 b32) (neg2 b49) (neg2 b33) (neg2 b47) b66 (neg2 b92)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b88 : ¬ v 88 := u3x0 h.g7.c1410 (neg2 b76) b45
  have b87 : v 87 := u3x0 h.g7.c1395 b88 b89
  have b6 : v 6 := u2x1 (d1886 v h) (neg2 b87)
  have b18 : ¬ v 18 := u8x6 (d1628 v h) (neg2 b87) (neg2 b60) b54 b61 (neg2 b53) b8 b66
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b20 : v 20 := u4x2 h.g4.c813 b18 b66 b21
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  exact u3x3 (d1805 v h) (neg2 b20) (neg2 b12) (neg2 b15)

theorem d3067 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 5 ∨ v 8 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b63 : v 63 := u4x0 (d3056 v h) b8 b48 (neg2 b60)
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b62 : ¬ v 62 := u4x0 (d2952 v h) b8 b48 (neg2 b60)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b7 : ¬ v 7 := u4x0 (d3017 v h) b8 b48 (neg2 b60)
  have b91 : ¬ v 91 := u3x0 h.g8.c1430 (neg2 b60) b7
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b47 : v 47 := u6x0 (d3057 v h) (neg2 b16) (neg2 b15) b61 b62 b48
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b21 : ¬ v 21 := u3x1 (d1770 v h) (neg2 b13) (neg2 b16)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b89 : ¬ v 89 := u8x0 (d3065 v h) (neg2 b33) (neg2 b5) (neg2 b63) (neg2 b92) b62 b8 b48
  have b49 : ¬ v 49 := u11x0 (d3066 v h) b89 (neg2 b33) (neg2 b5) (neg2 b47) (neg2 b63) (neg2 b92) (neg2 b13) b62 b8 (neg2 b60)
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b32 : ¬ v 32 := u4x0 h.g2.c499 (neg2 b33) (neg2 b46) (neg2 b47)
  have b35 : v 35 := u4x1 (d2932 v h) b32 (neg2 b92) (neg2 b63)
  have b88 : ¬ v 88 := u7x4 (d2277 v h) b32 (neg2 b92) (neg2 b13) (neg2 b5) b69 b66
  have b54 : ¬ v 54 := u8x0 (d3064 v h) (neg2 b35) (neg2 b46) (neg2 b33) b78 (neg2 b47) b66 (neg2 b92)
  have b87 : v 87 := u3x0 h.g7.c1395 b88 b89
  have b80 : v 80 := u6x0 (d3059 v h) b54 b78 (neg2 b63) b61 b62
  have b6 : v 6 := u2x1 (d1886 v h) (neg2 b87)
  have b53 : v 53 := u3x2 h.g8.c1444 (neg2 b92) (neg2 b80)
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b18 : ¬ v 18 := u8x6 (d1628 v h) (neg2 b87) (neg2 b60) b54 b61 (neg2 b53) b8 b66
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b20 : v 20 := u4x2 h.g4.c813 b18 b66 b21
  exact u3x3 (d1805 v h) (neg2 b20) (neg2 b12) (neg2 b15)

theorem d3068 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 49 ∨ ¬ v 24 ∨ ¬ v 89 ∨ v 33 ∨ ¬ v 5 ∨ ¬ v 63 ∨ v 61 ∨ ¬ v 92 ∨ ¬ v 13 ∨ v 7 ∨ v 62 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b47 : v 47 := u6x0 (d3057 v h) (neg2 b16) (neg2 b15) b61 b62 b48
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b14)
  have b29 : ¬ v 29 := u9x8 (d2155 v h) b7 (neg2 b92) (neg2 b14) b61 b48 (neg2 b47) (neg2 b5) (neg2 b89)
  have b39 : v 39 := u8x0 (d3026 v h) b72 (neg2 b14) (neg2 b49) b66 (neg2 b47) (neg2 b92) b62
  have b70 : ¬ v 70 := u4x2 h.g5.c934 b29 b33 b62
  have b34 : v 34 := u4x2 h.g5.c937 b29 b33 b62
  have b36 : ¬ v 36 := u4x2 h.g1.c318 (neg2 b15) (neg2 b18) (neg2 b39)
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b31 : v 31 := u3x2 h.g7.c1416 (neg2 b89) (neg2 b71)
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b59 : v 59 := u5x2 (d2638 v h) (neg2 b31) (neg2 b24) (neg2 b5) b61
  have b41 : ¬ v 41 := u4x3 h.g2.c479 (neg2 b32) (neg2 b34) (neg2 b39)
  have b40 : v 40 := u4x1 h.g5.c1045 b36 b41 b62
  have b46 : ¬ v 46 := u4x2 h.g3.c541 (neg2 b39) (neg2 b40) (neg2 b47)
  have b54 : ¬ v 54 := u8x0 (d1585 v h) (neg2 b47) b78 (neg2 b39) (neg2 b49) (neg2 b92) b66 (neg2 b40)
  have b51 : v 51 := u10x1 (d2337 v h) b6 (neg2 b59) b54 (neg2 b49) b46 b48 (neg2 b34) (neg2 b32) b66
  have b50 : v 50 := u6x0 (d2368 v h) b7 (neg2 b92) b54 (neg2 b34) (neg2 b32)
  exact u3x3 (d2263 v h) (neg2 b63) (neg2 b50) (neg2 b51)

theorem d3069 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 18 ∨ ¬ v 63 ∨ ¬ v 92 ∨ ¬ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b35 : ¬ v 35 := u3x2 (d1782 v h) (neg2 b13) (neg2 b30)
  have b32 : ¬ v 32 := u4x3 h.g1.c302 (neg2 b16) (neg2 b18) (neg2 b30)
  exact u4x4 (d2932 v h) b32 b35 (neg2 b92) (neg2 b63)

theorem d3070 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 40 ∨ ¬ v 42 ∨ ¬ v 46 ∨ v 78 ∨ ¬ v 47 ∨ v 66 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b53 : ¬ v 53 := u4x2 h.g3.c583 (neg2 b46) (neg2 b47) (neg2 b54)
  have b56 : ¬ v 56 := u4x3 h.g3.c566 (neg2 b40) (neg2 b42) (neg2 b54)
  exact u5x5 (d2415 v h) b53 b56 b78 b66 (neg2 b92)

theorem d3071 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 32 ∨ ¬ v 34 ∨ ¬ v 18 ∨ ¬ v 63 ∨ v 61 ∨ ¬ v 92 ∨ v 7 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b80 : v 80 := u6x0 (d3059 v h) b54 b78 (neg2 b63) b61 b62
  have b50 : v 50 := u6x0 (d2368 v h) b7 (neg2 b92) b54 (neg2 b34) (neg2 b32)
  have b53 : v 53 := u3x2 h.g8.c1444 (neg2 b92) (neg2 b80)
  exact u4x4 h.g1.c360 (neg2 b15) (neg2 b18) (neg2 b50) (neg2 b53)

theorem d3072 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 54 ∨ ¬ v 46 ∨ v 78 ∨ ¬ v 47 ∨ v 72 ∨ v 66 ∨ v 61 ∨ ¬ v 92 ∨ ¬ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b42 : v 42 := u5x1 (d2396 v h) b39 b66 b72 (neg2 b92)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b37 : ¬ v 37 := u3x0 (d1788 v h) (neg2 b42) (neg2 b13)
  have b40 : ¬ v 40 := u8x1 (d3070 v h) (neg2 b54) (neg2 b42) (neg2 b46) b78 (neg2 b47) b66 (neg2 b92)
  exact u4x4 h.g5.c1069 b37 b40 (neg2 b73) b61

theorem d3073 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 33 ∨ ¬ v 5 ∨ ¬ v 63 ∨ ¬ v 92 ∨ ¬ v 68 ∨ ¬ v 13 ∨ v 7 ∨ v 62 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b47 : v 47 := u6x0 (d3057 v h) (neg2 b16) (neg2 b15) b61 b62 b48
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b30 : ¬ v 30 := u5x0 (d3069 v h) (neg2 b18) (neg2 b63) (neg2 b92) (neg2 b13)
  have b59 : v 59 := u4x2 h.g5.c958 b30 b33 b61
  have b34 : v 34 := u4x2 h.g5.c964 b30 b33 b61
  have b71 : v 71 := u4x1 (d2979 v h) b30 b61 b33
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b49 : ¬ v 49 := u13x1 (d3068 v h) (neg2 b14) (neg2 b24) (neg2 b89) b33 (neg2 b5) (neg2 b63) b61 (neg2 b92) (neg2 b13) b7 b62 b48
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b54 : v 54 := u9x0 (d3071 v h) (neg2 b32) (neg2 b34) (neg2 b18) (neg2 b63) b61 (neg2 b92) b7 b62
  have b39 : v 39 := u10x0 (d3072 v h) (neg2 b54) (neg2 b46) b78 (neg2 b47) b72 b66 b61 (neg2 b92) (neg2 b13)
  have b36 : ¬ v 36 := u4x2 h.g1.c318 (neg2 b15) (neg2 b18) (neg2 b39)
  have b41 : ¬ v 41 := u4x3 h.g2.c479 (neg2 b32) (neg2 b34) (neg2 b39)
  have b40 : ¬ v 40 := u4x1 h.g3.c541 (neg2 b39) (neg2 b46) (neg2 b47)
  exact u4x4 h.g5.c1045 b36 b40 b41 b62

theorem d3074 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 89 ∨ v 33 ∨ ¬ v 5 ∨ v 69 ∨ v 66 ∨ ¬ v 16 ∨ v 61 ∨ ¬ v 92 ∨ ¬ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b21 : ¬ v 21 := u3x1 (d1770 v h) (neg2 b13) (neg2 b16)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b32 : v 32 := u7x0 (d2277 v h) (neg2 b92) (neg2 b13) (neg2 b5) (neg2 b88) b69 b66
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b18 : v 18 := u4x0 h.g4.c810 b66 (neg2 b64) b21
  have b30 : ¬ v 30 := u4x2 h.g1.c302 (neg2 b16) (neg2 b18) (neg2 b32)
  exact u4x4 h.g5.c958 b30 b33 b59 b61

theorem d3075 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 8 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b7 : ¬ v 7 := u4x0 (d3017 v h) b8 b48 (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b63 : v 63 := u4x0 (d3056 v h) b8 b48 (neg2 b60)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b21 : ¬ v 21 := u3x1 (d1770 v h) (neg2 b13) (neg2 b16)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : ¬ v 91 := u3x0 h.g8.c1430 (neg2 b60) b7
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b68 : v 68 := u3x1 (d1849 v h) (neg2 b60) b7
  have b62 : ¬ v 62 := u4x0 (d2952 v h) b8 b48 (neg2 b60)
  have b33 : ¬ v 33 := u5x0 (d3067 v h) (neg2 b5) b8 b48 (neg2 b60)
  have b89 : ¬ v 89 := u11x0 (d3073 v h) b33 (neg2 b5) (neg2 b63) (neg2 b92) (neg2 b68) (neg2 b13) b7 b62 b8 b48
  have b6 : v 6 := u10x0 (d3074 v h) b89 b33 (neg2 b5) b69 b66 (neg2 b16) b61 (neg2 b92) (neg2 b13)
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b59 : ¬ v 59 := u3x0 (d1869 v h) b14 b8
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b20 : ¬ v 20 := u3x0 (d1805 v h) (neg2 b12) (neg2 b15)
  have b18 : ¬ v 18 := u5x1 (d3069 v h) (neg2 b30) (neg2 b63) (neg2 b92) (neg2 b13)
  exact u4x4 h.g4.c822 b18 (neg2 b63) b20 b21

theorem d3076 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 33 ∨ v 30 ∨ ¬ v 18 ∨ ¬ v 47 ∨ ¬ v 63 ∨ ¬ v 92 ∨ v 62 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b80 : v 80 := u9x1 (d3061 v h) b78 (neg2 b49) (neg2 b33) (neg2 b47) (neg2 b63) b61 (neg2 b92) b62
  have b32 : v 32 := u7x1 (d2943 v h) (neg2 b92) b30 (neg2 b49) (neg2 b63) (neg2 b47) b8
  have b53 : v 53 := u3x2 h.g8.c1444 (neg2 b92) (neg2 b80)
  have b54 : ¬ v 54 := u8x0 (d3058 v h) b78 (neg2 b32) (neg2 b49) (neg2 b33) (neg2 b47) b66 (neg2 b92)
  have b50 : ¬ v 50 := u4x2 h.g1.c360 (neg2 b15) (neg2 b18) (neg2 b53)
  have b51 : ¬ v 51 := u4x2 h.g1.c365 (neg2 b16) (neg2 b18) (neg2 b53)
  have b55 : v 55 := u4x2 h.g6.c1261 b50 b54 b62
  have b59 : v 59 := u4x2 h.g6.c1282 b51 b54 b61
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b39 : v 39 := u8x0 (d3026 v h) b72 (neg2 b14) (neg2 b49) b66 (neg2 b47) (neg2 b92) b62
  have b36 : ¬ v 36 := u4x2 h.g1.c318 (neg2 b15) (neg2 b18) (neg2 b39)
  have b40 : ¬ v 40 := u4x3 h.g2.c478 (neg2 b32) (neg2 b33) (neg2 b39)
  exact u6x6 (d2137 v h) b40 b36 (neg2 b53) (neg2 b55) b62 (neg2 b92)

theorem d3077 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 30 ∨ ¬ v 18 ∨ ¬ v 63 ∨ ¬ v 92 ∨ v 62 ∨ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b47 : v 47 := u6x0 (d3057 v h) (neg2 b16) (neg2 b15) b61 b62 b48
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b49 : ¬ v 49 := u9x0 (d3076 v h) (neg2 b33) b30 (neg2 b18) (neg2 b47) (neg2 b63) (neg2 b92) b62 b8
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b32 : ¬ v 32 := u4x0 h.g2.c499 (neg2 b33) (neg2 b46) (neg2 b47)
  have b35 : v 35 := u4x1 (d2932 v h) b32 (neg2 b92) (neg2 b63)
  have b54 : ¬ v 54 := u8x0 (d3064 v h) (neg2 b35) (neg2 b46) (neg2 b33) b78 (neg2 b47) b66 (neg2 b92)
  have b80 : v 80 := u6x0 (d3059 v h) b54 b78 (neg2 b63) b61 b62
  have b53 : v 53 := u3x2 h.g8.c1444 (neg2 b92) (neg2 b80)
  have b50 : ¬ v 50 := u4x2 h.g1.c360 (neg2 b15) (neg2 b18) (neg2 b53)
  have b51 : ¬ v 51 := u4x2 h.g1.c365 (neg2 b16) (neg2 b18) (neg2 b53)
  have b55 : v 55 := u4x2 h.g6.c1261 b50 b54 b62
  have b59 : v 59 := u4x2 h.g6.c1282 b51 b54 b61
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b39 : v 39 := u8x1 (d2988 v h) b72 (neg2 b14) (neg2 b35) b66 (neg2 b33) (neg2 b92) b62
  have b36 : ¬ v 36 := u4x2 h.g1.c318 (neg2 b15) (neg2 b18) (neg2 b39)
  have b40 : ¬ v 40 := u4x1 h.g3.c541 (neg2 b39) (neg2 b46) (neg2 b47)
  exact u6x6 (d2137 v h) b40 b36 (neg2 b53) (neg2 b55) b62 (neg2 b92)

theorem d3078 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 54 ∨ ¬ v 32 ∨ ¬ v 14 ∨ ¬ v 34 ∨ ¬ v 18 ∨ v 78 ∨ ¬ v 47 ∨ v 72 ∨ v 66 ∨ ¬ v 15 ∨ ¬ v 92 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b39 : v 39 := u8x0 (d3026 v h) b72 (neg2 b14) (neg2 b49) b66 (neg2 b47) (neg2 b92) b62
  have b36 : ¬ v 36 := u4x2 h.g1.c318 (neg2 b15) (neg2 b18) (neg2 b39)
  have b41 : ¬ v 41 := u4x3 h.g2.c479 (neg2 b32) (neg2 b34) (neg2 b39)
  have b40 : ¬ v 40 := u8x7 (d1585 v h) (neg2 b54) (neg2 b47) b78 (neg2 b39) (neg2 b49) (neg2 b92) b66
  exact u4x4 h.g5.c1045 b36 b40 b41 b62

theorem d3079 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b62 : ¬ v 62 := u4x0 (d2952 v h) b8 b48 (neg2 b60)
  have b7 : ¬ v 7 := u4x0 (d3017 v h) b8 b48 (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b91 : ¬ v 91 := u3x0 h.g8.c1430 (neg2 b60) b7
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b63 : v 63 := u4x0 (d3056 v h) b8 b48 (neg2 b60)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b47 : v 47 := u6x0 (d3057 v h) (neg2 b16) (neg2 b15) b61 b62 b48
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b5 : ¬ v 5 := u4x0 (d3075 v h) b8 b48 (neg2 b60)
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b30 : ¬ v 30 := u5x0 (d3069 v h) (neg2 b18) (neg2 b63) (neg2 b92) (neg2 b13)
  have b33 : ¬ v 33 := u8x0 (d3077 v h) b30 (neg2 b18) (neg2 b63) (neg2 b92) b62 b8 b48
  have b59 : v 59 := u4x2 h.g5.c958 b30 b33 b61
  have b34 : v 34 := u4x2 h.g5.c964 b30 b33 b61
  have b71 : v 71 := u4x1 (d2979 v h) b30 b61 b33
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b54 : v 54 := u9x0 (d3071 v h) (neg2 b32) (neg2 b34) (neg2 b18) (neg2 b63) b61 (neg2 b92) b7 b62
  have b49 : ¬ v 49 := u13x0 (d3078 v h) (neg2 b54) (neg2 b32) (neg2 b14) (neg2 b34) (neg2 b18) b78 (neg2 b47) b72 b66 (neg2 b15) (neg2 b92) b62
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b39 : v 39 := u10x0 (d3072 v h) (neg2 b54) (neg2 b46) b78 (neg2 b47) b72 b66 b61 (neg2 b92) (neg2 b13)
  have b40 : ¬ v 40 := u4x1 h.g3.c541 (neg2 b39) (neg2 b46) (neg2 b47)
  have b36 : ¬ v 36 := u4x2 h.g1.c318 (neg2 b15) (neg2 b18) (neg2 b39)
  have b41 : ¬ v 41 := u4x3 h.g2.c479 (neg2 b32) (neg2 b34) (neg2 b39)
  exact u4x4 h.g5.c1045 b36 b40 b41 b62

theorem d3080 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 35 ∨ ¬ v 89 ∨ ¬ v 14 ∨ ¬ v 65 ∨ ¬ v 44 ∨ v 47 ∨ ¬ v 49 ∨ v 66 ∨ v 61 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b80 : ¬ v 80 := u5x0 (d2157 v h) (neg2 b7) (neg2 b92) (neg2 b5) (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b67 : v 67 := u4x2 h.g5.c996 b32 b66 b35
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  have b69 : v 69 := u5x2 (d3041 v h) b32 b35 b66 (neg2 b92)
  have b26 : v 26 := u4x1 h.g4.c881 b23 (neg2 b67) (neg2 b68)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b31 : ¬ v 31 := u4x2 h.g1.c391 (neg2 b24) (neg2 b26) (neg2 b33)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b72 : ¬ v 72 := u3x0 (d2150 v h) (neg2 b30) (neg2 b29)
  have b64 : v 64 := u5x2 (d2581 v h) (neg2 b29) (neg2 b89) b63 (neg2 b14)
  have b19 : v 19 := u6x1 (d3037 v h) b35 b31 (neg2 b89) (neg2 b65) b63
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b38 : ¬ v 38 := u8x0 (d2623 v h) (neg2 b26) (neg2 b24) (neg2 b92) b61 (neg2 b7) (neg2 b5) b72
  have b73 : v 73 := u8x1 (d2896 v h) b72 (neg2 b26) (neg2 b89) b61 (neg2 b92) (neg2 b7) (neg2 b5)
  have b42 : v 42 := u4x3 h.g5.c1080 b38 b63 (neg2 b73)
  have b40 : v 40 := u9x2 (d2409 v h) (neg2 b42) b61 (neg2 b49) b47 (neg2 b14) (neg2 b19) (neg2 b18) (neg2 b92)
  have b54 : ¬ v 54 := u9x0 (d2855 v h) (neg2 b40) (neg2 b42) (neg2 b19) (neg2 b34) (neg2 b64) b66 (neg2 b65) (neg2 b33)
  have b56 : ¬ v 56 := u7x0 (d2869 v h) (neg2 b40) (neg2 b42) (neg2 b79) (neg2 b44) b61 (neg2 b49)
  exact u4x4 h.g6.c1260 b50 b54 (neg2 b79) b56

theorem d3081 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 47 ∨ v 66 ∨ v 61 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b45 : ¬ v 45 := u6x0 (d2378 v h) b47 b61 (neg2 b92) (neg2 b7) (neg2 b5)
  have b65 : v 65 := u4x3 h.g6.c1189 b45 b63 b48
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  have b49 : v 49 := u6x1 (d2608 v h) b48 b63 (neg2 b7) (neg2 b5) b66
  have b43 : ¬ v 43 := u3x0 (d1830 v h) (neg2 b49) (neg2 b14)
  have b89 : v 89 := u7x2 (d2412 v h) b48 b45 (neg2 b7) b43 b47 (neg2 b92)
  have b35 : ¬ v 35 := u14x1 (d2853 v h) (neg2 b14) (neg2 b89) b66 (neg2 b18) (neg2 b44) b61 (neg2 b92) (neg2 b33) (neg2 b49) b63 (neg2 b7) (neg2 b5) b48
  have b32 : v 32 := u15x0 (d3080 v h) b35 (neg2 b89) (neg2 b14) (neg2 b65) (neg2 b44) b47 (neg2 b49) b66 b61 (neg2 b7) (neg2 b5) (neg2 b33) (neg2 b92) b63
  have b31 : ¬ v 31 := u4x2 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b32)
  have b19 : ¬ v 19 := u4x1 h.g1.c310 (neg2 b18) (neg2 b32) (neg2 b33)
  exact u6x6 (d3037 v h) b35 b19 b31 (neg2 b89) (neg2 b65) b63

theorem d3082 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 32 ∨ ¬ v 12 ∨ v 66 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  have b69 : v 69 := u5x2 (d3041 v h) b32 b35 b66 (neg2 b92)
  have b29 : ¬ v 29 := u3x2 (d1817 v h) (neg2 b34) (neg2 b12)
  exact u2x2 (d1875 v h) (neg2 b69) b29

theorem d3083 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 47 ∨ v 66 ∨ v 61 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b14 : ¬ v 14 := u10x0 (d3081 v h) b47 b66 b61 (neg2 b7) (neg2 b5) (neg2 b33) (neg2 b92) b63 b48
  have b12 : v 12 := u4x2 h.g4.c705 b6 b63 b14
  have b45 : ¬ v 45 := u6x0 (d2378 v h) b47 b61 (neg2 b92) (neg2 b7) (neg2 b5)
  have b65 : v 65 := u4x3 h.g6.c1189 b45 b63 b48
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b59 : ¬ v 59 := u4x2 h.g3.c702 b6 b63 b14
  have b32 : ¬ v 32 := u6x1 (d2861 v h) (neg2 b18) (neg2 b65) b59 (neg2 b33) (neg2 b7)
  have b35 : v 35 := u5x0 (d3082 v h) b32 (neg2 b12) b66 (neg2 b92)
  have b11 : ¬ v 11 := u4x1 h.g0.c17 (neg2 b7) (neg2 b8) (neg2 b12)
  have b49 : v 49 := u6x1 (d2608 v h) b48 b63 (neg2 b7) (neg2 b5) b66
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  have b13 : ¬ v 13 := u3x1 (d1794 v h) (neg2 b44) (neg2 b49)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b26 : v 26 := u7x1 (d2571 v h) b11 (neg2 b24) (neg2 b68) (neg2 b8) b13 b14
  have b39 : ¬ v 39 := u10x0 (d2850 v h) (neg2 b35) (neg2 b89) b61 (neg2 b33) (neg2 b49) b63 (neg2 b7) (neg2 b5) b48
  have b72 : v 72 := u12x0 (d2851 v h) (neg2 b26) (neg2 b35) (neg2 b89) b61 (neg2 b92) (neg2 b33) (neg2 b49) b63 (neg2 b7) (neg2 b5) b48
  have b42 : v 42 := u5x1 (d2428 v h) b39 (neg2 b12) b66 (neg2 b92)
  have b37 : v 37 := u2x1 (d1882 v h) (neg2 b72)
  exact u4x4 h.g3.c536 (neg2 b37) (neg2 b42) (neg2 b44) (neg2 b49)

theorem d3084 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 66 ∨ v 61 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b49 : v 49 := u6x1 (d2608 v h) b48 b63 (neg2 b7) (neg2 b5) b66
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b45 : ¬ v 45 := u6x0 (d2378 v h) b47 b61 (neg2 b92) (neg2 b7) (neg2 b5)
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  have b65 : v 65 := u4x3 h.g6.c1189 b45 b63 b48
  have b77 : ¬ v 77 := u4x3 h.g6.c1190 b45 b63 b48
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b14 : ¬ v 14 := u10x0 (d3081 v h) b47 b66 b61 (neg2 b7) (neg2 b5) (neg2 b33) (neg2 b92) b63 b48
  have b59 : ¬ v 59 := u4x2 h.g3.c702 b6 b63 b14
  have b12 : v 12 := u4x2 h.g4.c705 b6 b63 b14
  have b32 : ¬ v 32 := u6x1 (d2861 v h) (neg2 b18) (neg2 b65) b59 (neg2 b33) (neg2 b7)
  have b19 : v 19 := u4x1 h.g4.c797 b16 b59 (neg2 b65)
  have b35 : v 35 := u5x0 (d3082 v h) b32 (neg2 b12) b66 (neg2 b92)
  have b30 : ¬ v 30 := u4x0 h.g2.c494 (neg2 b35) (neg2 b44) (neg2 b49)
  have b70 : v 70 := u7x1 (d2311 v h) b30 (neg2 b19) (neg2 b18) b61 (neg2 b92) b59
  have b89 : ¬ v 89 := u11x0 (d3083 v h) b47 b66 b61 (neg2 b7) (neg2 b5) (neg2 b33) (neg2 b92) b63 (neg2 b8) b48
  have b76 : ¬ v 76 := u6x2 (d2414 v h) b45 b89 (neg2 b7) b47 (neg2 b92)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b75 : v 75 := u3x0 h.g8.c1447 b76 b77
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  exact u9x9 (d2287 v h) b78 (neg2 b31) (neg2 b92) b63 (neg2 b8) b66 (neg2 b5) (neg2 b7) (neg2 b88)

theorem d3085 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 35 ∨ ¬ v 47 ∨ v 66 ∨ v 61 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 92 ∨ v 63 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b49 : v 49 := u6x1 (d2608 v h) b48 b63 (neg2 b7) (neg2 b5) b66
  have b31 : v 31 := u11x2 (d2902 v h) (neg2 b89) b66 b61 (neg2 b92) (neg2 b49) b63 (neg2 b47) (neg2 b7) (neg2 b5) b48
  have b69 : ¬ v 69 := u9x0 (d2893 v h) (neg2 b89) b61 (neg2 b92) (neg2 b49) (neg2 b47) (neg2 b7) (neg2 b5) b48
  have b32 : ¬ v 32 := u4x3 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31)
  exact u5x5 (d3041 v h) b32 b35 b69 b66 (neg2 b92)

theorem d3086 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 66 ∨ v 61 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b47 : v 47 := u10x0 (d3084 v h) b66 b61 (neg2 b7) (neg2 b5) (neg2 b33) (neg2 b92) b63 (neg2 b8) b48
  have b49 : v 49 := u6x1 (d2608 v h) b48 b63 (neg2 b7) (neg2 b5) b66
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b89 : ¬ v 89 := u10x0 (d3085 v h) b35 (neg2 b47) b66 b61 (neg2 b7) (neg2 b5) (neg2 b92) b63 b48
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b43 : ¬ v 43 := u3x0 (d1830 v h) (neg2 b49) (neg2 b14)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b45 : v 45 := u5x0 (d2903 v h) b75 (neg2 b88) b63 b48
  have b31 : ¬ v 31 := u8x0 (d2288 v h) (neg2 b92) (neg2 b14) (neg2 b8) b66 (neg2 b5) (neg2 b7) (neg2 b88)
  have b67 : ¬ v 67 := u7x0 (d2904 v h) (neg2 b45) b61 (neg2 b68) b63 (neg2 b5) b48
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b32 : v 32 := u4x0 h.g5.c996 b66 b67 b35
  exact u5x5 (d2372 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66

theorem d3087 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 61 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b49 : v 49 := u6x1 (d2608 v h) b48 b63 (neg2 b7) (neg2 b5) b66
  have b47 : v 47 := u10x0 (d3084 v h) b66 b61 (neg2 b7) (neg2 b5) (neg2 b33) (neg2 b92) b63 (neg2 b8) b48
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b14 : ¬ v 14 := u10x0 (d3086 v h) b66 b61 (neg2 b7) (neg2 b5) (neg2 b33) (neg2 b92) b63 (neg2 b8) b48
  have b12 : v 12 := u4x2 h.g4.c705 b6 b63 b14
  have b32 : v 32 := u5x1 (d3082 v h) b35 (neg2 b12) b66 (neg2 b92)
  have b31 : ¬ v 31 := u4x2 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b32)
  have b34 : ¬ v 34 := u5x2 (d2372 v h) (neg2 b47) (neg2 b33) (neg2 b32) b66
  exact u4x4 h.g5.c975 b31 b63 b34 b35

theorem d3088 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b66 : v 66 := u9x0 (d3087 v h) b61 (neg2 b7) (neg2 b5) (neg2 b33) (neg2 b92) b63 (neg2 b8) b48
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b89 : ¬ v 89 := u3x0 h.g7.c1415 (neg2 b68) b24
  have b64 : v 64 := u4x2 h.g5.c896 b24 (neg2 b66) (neg2 b68)
  have b27 : v 27 := u4x2 h.g5.c902 b24 (neg2 b66) (neg2 b68)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b12 : ¬ v 12 := u3x2 (d1811 v h) (neg2 b27) (neg2 b22)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b52 : v 52 := u8x0 (d2286 v h) b78 (neg2 b92) b63 b6 (neg2 b8) (neg2 b7) (neg2 b88)
  have b65 : v 65 := u3x1 (d1861 v h) b12 b6
  have b51 : ¬ v 51 := u3x2 (d1796 v h) (neg2 b5) (neg2 b52)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b54 : v 54 := u4x1 h.g6.c1282 b51 b59 b61
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b31 : ¬ v 31 := u4x0 h.g2.c517 (neg2 b33) (neg2 b52) (neg2 b54)
  have b19 : v 19 := u4x1 h.g4.c773 b15 (neg2 b64) (neg2 b65)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  exact u8x8 (d2643 v h) b70 (neg2 b92) (neg2 b19) (neg2 b18) b59 b61 (neg2 b7) b69

theorem d3089 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 47 ∨ v 66 ∨ v 89 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b49 : v 49 := u6x1 (d2608 v h) b48 b63 (neg2 b7) (neg2 b5) b66
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b78 : ¬ v 78 := u7x0 (d2289 v h) (neg2 b92) (neg2 b14) (neg2 b8) (neg2 b5) (neg2 b7) (neg2 b88)
  have b43 : ¬ v 43 := u3x0 (d1830 v h) (neg2 b49) (neg2 b14)
  have b52 : v 52 := u8x0 (d2286 v h) b78 (neg2 b92) b63 b6 (neg2 b8) (neg2 b7) (neg2 b88)
  have b45 : v 45 := u7x1 (d2412 v h) b48 b89 (neg2 b7) b43 b47 (neg2 b92)
  have b53 : ¬ v 53 := u4x3 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b52)
  exact u7x7 (d2417 v h) b53 b78 b66 (neg2 b88) (neg2 b49) (neg2 b45) (neg2 b92)

theorem d3090 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 71 ∨ v 66 ∨ ¬ v 88 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b49 : v 49 := u6x1 (d2608 v h) b48 b63 (neg2 b7) (neg2 b5) b66
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b52 : v 52 := u8x0 (d2286 v h) b78 (neg2 b92) b63 b6 (neg2 b8) (neg2 b7) (neg2 b88)
  have b31 : ¬ v 31 := u9x1 (d2287 v h) b78 (neg2 b92) b63 (neg2 b8) b66 (neg2 b5) (neg2 b7) (neg2 b88)
  have b53 : ¬ v 53 := u4x3 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b52)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b45 : ¬ v 45 := u7x5 (d2417 v h) b53 b78 b66 (neg2 b88) (neg2 b49) (neg2 b92)
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b75 : v 75 := u5x1 (d2903 v h) b45 (neg2 b88) b63 b48
  exact u2x2 (d2864 v h) (neg2 b69) (neg2 b75)

theorem d3091 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 66 ∨ ¬ v 88 ∨ ¬ v 12 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b49 : v 49 := u6x1 (d2608 v h) b48 b63 (neg2 b7) (neg2 b5) b66
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b35 : v 35 := u5x0 (d3082 v h) b32 (neg2 b12) b66 (neg2 b92)
  have b78 : v 78 := u10x0 (d3090 v h) b71 b66 (neg2 b88) (neg2 b7) (neg2 b5) (neg2 b92) b63 (neg2 b8) b48
  have b50 : v 50 := u2x1 (d1878 v h) (neg2 b78)
  have b75 : ¬ v 75 := u2x0 (d2300 v h) (neg2 b78)
  have b29 : ¬ v 29 := u2x1 (d1989 v h) (neg2 b50)
  have b45 : v 45 := u5x0 (d2903 v h) b75 (neg2 b88) b63 b48
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b31 : ¬ v 31 := u4x0 h.g2.c498 (neg2 b35) (neg2 b45) (neg2 b49)
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  exact u3x3 h.g7.c1408 (neg2 b88) (neg2 b70) b31

theorem d3092 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 88 ∨ ¬ v 12 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b31 : ¬ v 31 := u4x2 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b32)
  have b29 : ¬ v 29 := u3x2 (d1815 v h) (neg2 b8) (neg2 b32)
  have b34 : ¬ v 34 := u4x3 h.g0.c206 (neg2 b8) (neg2 b12) (neg2 b32)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b71 : ¬ v 71 := u4x3 h.g5.c974 b31 b63 b34
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d3093 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b5 : v 5 := u3x0 (d1841 v h) (neg2 b62) (neg2 b60)
  have b7 : v 7 := u3x2 (d1850 v h) (neg2 b60) (neg2 b62)
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b61 : v 61 := u8x0 (d3088 v h) (neg2 b7) (neg2 b5) (neg2 b33) (neg2 b92) b63 (neg2 b8) b48
  have b89 : ¬ v 89 := u3x0 h.g7.c1414 (neg2 b61) b6
  have b12 : v 12 := u5x3 (d2308 v h) (neg2 b61) (neg2 b5) (neg2 b7) (neg2 b92)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b32 : ¬ v 32 := u7x0 (d3092 v h) (neg2 b88) (neg2 b12) (neg2 b7) (neg2 b5) b63 (neg2 b8)
  have b66 : v 66 := u10x1 (d3091 v h) b32 (neg2 b88) (neg2 b12) (neg2 b7) (neg2 b5) (neg2 b92) b63 (neg2 b8) b48
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b27 : ¬ v 27 := u3x0 (d1811 v h) (neg2 b22) (neg2 b12)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  exact u4x4 h.g4.c893 b24 b63 b27 (neg2 b68)

theorem d3094 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 32 ∨ v 66 ∨ v 14 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 61 ∨ v 62 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b47 : v 47 := u4x1 h.g6.c1180 b44 b48 b61
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b69 : v 69 := u5x2 (d3041 v h) b32 b35 b66 (neg2 b92)
  have b12 : ¬ v 12 := u5x2 (d3082 v h) b35 b32 b66 (neg2 b92)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b6 : v 6 := u3x2 (d1863 v h) b14 b12
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b52 : v 52 := u7x0 (d2096 v h) (neg2 b49) b63 (neg2 b47) b62 (neg2 b89) b50
  have b19 : v 19 := u6x1 (d3037 v h) b35 b31 (neg2 b89) (neg2 b65) b63
  have b53 : ¬ v 53 := u4x3 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b52)
  have b79 : ¬ v 79 := u7x0 (d2159 v h) b62 (neg2 b49) (neg2 b18) (neg2 b19) (neg2 b47) (neg2 b29)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  exact u3x3 h.g8.c1448 b78 b79 b80

theorem d3095 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 66 ∨ v 5 ∨ ¬ v 7 ∨ ¬ v 92 ∨ v 63 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8)
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b6 : ¬ v 6 := u6x0 (d2450 v h) b49 (neg2 b45) (neg2 b92) b66 (neg2 b8)
  have b47 : v 47 := u8x1 (d1516 v h) b5 (neg2 b8) b63 (neg2 b7) (neg2 b60) (neg2 b46) b75
  have b59 : ¬ v 59 := u4x2 h.g3.c702 b6 b63 b14
  have b19 : ¬ v 19 := u4x1 h.g1.c352 (neg2 b18) (neg2 b46) (neg2 b47)
  exact u4x4 h.g4.c797 b16 b19 b59 (neg2 b65)

theorem d3096 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 7 ∨ v 61 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b5 : ¬ v 5 := u8x2 (d3088 v h) b61 (neg2 b7) (neg2 b33) (neg2 b92) b63 (neg2 b8) b48
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b62 : ¬ v 62 := u6x0 (d3093 v h) (neg2 b33) (neg2 b92) b63 b48 (neg2 b60)
  have b49 : v 49 := u8x0 (d3095 v h) b66 b5 (neg2 b7) (neg2 b92) b63 b48 (neg2 b60)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b32 : v 32 := u14x1 (d3094 v h) (neg2 b49) b66 b14 (neg2 b89) (neg2 b65) (neg2 b13) b61 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8) b48
  have b47 : v 47 := u4x1 h.g6.c1180 b44 b48 b61
  have b34 : ¬ v 34 := u5x2 (d2372 v h) (neg2 b47) (neg2 b33) (neg2 b32) b66
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b7) (neg2 b13) (neg2 b32)
  have b59 : v 59 := u6x3 (d2861 v h) (neg2 b18) (neg2 b32) (neg2 b65) (neg2 b33) (neg2 b7)
  have b31 : v 31 := u4x0 h.g5.c975 b63 b34 b35
  have b6 : v 6 := u3x2 (d1860 v h) b14 (neg2 b59)
  exact u4x4 h.g0.c201 (neg2 b6) (neg2 b8) (neg2 b31) (neg2 b32)

theorem d3097 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 59 ∨ ¬ v 18 ∨ ¬ v 65 ∨ ¬ v 7 ∨ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b37 : ¬ v 37 := u3x0 (d1785 v h) (neg2 b39) (neg2 b7)
  exact u7x7 (d2994 v h) b59 b37 (neg2 b39) b16 (neg2 b18) b61 (neg2 b65)

theorem d3098 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 39 ∨ v 69 ∨ v 72 ∨ ¬ v 89 ∨ ¬ v 13 ∨ v 61 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b47 : v 47 := u4x1 h.g6.c1180 b44 b48 b61
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b31 : ¬ v 31 := u10x4 (d2972 v h) b39 b72 b61 (neg2 b92) (neg2 b33) (neg2 b49) (neg2 b47) (neg2 b13) b63
  exact u5x5 (d1998 v h) b31 (neg2 b89) b35 b69 b63

theorem d3099 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 61 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b5 : ¬ v 5 := u8x2 (d3088 v h) b61 (neg2 b7) (neg2 b33) (neg2 b92) b63 (neg2 b8) b48
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b66 : v 66 := u8x0 (d3096 v h) (neg2 b7) b61 (neg2 b33) (neg2 b92) b63 b48 (neg2 b60)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b6 : ¬ v 6 := u3x2 (d1808 v h) (neg2 b22) (neg2 b24)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b59 : ¬ v 59 := u4x2 h.g3.c702 b6 b63 b14
  have b39 : ¬ v 39 := u6x0 (d3097 v h) b59 (neg2 b18) (neg2 b65) (neg2 b7) b61
  have b49 : ¬ v 49 := u11x0 (d3098 v h) b39 b69 b72 (neg2 b89) (neg2 b13) b61 (neg2 b33) (neg2 b92) b63 b48
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b43 : ¬ v 43 := u4x2 h.g2.c422 (neg2 b22) (neg2 b24) (neg2 b45)
  have b31 : ¬ v 31 := u6x5 (d2123 v h) (neg2 b33) (neg2 b24) b59 (neg2 b45) b61
  have b47 : v 47 := u4x1 h.g6.c1155 b43 b48 b49
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  exact u10x10 (d2993 v h) b39 (neg2 b35) b72 (neg2 b33) b61 (neg2 b92) (neg2 b45) (neg2 b47) (neg2 b13) b63

theorem d3100 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 89 ∨ ¬ v 5 ∨ v 66 ∨ ¬ v 13 ∨ v 7 ∨ v 61 ∨ v 62 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b44 : ¬ v 44 := u5x0 (d3018 v h) (neg2 b5) b63 (neg2 b13) b48
  have b47 : v 47 := u4x1 h.g6.c1180 b44 b48 b61
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b31 : v 31 := u11x0 (d3019 v h) (neg2 b89) (neg2 b65) b35 (neg2 b47) b75 (neg2 b5) b63 b61 b7 b48
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b59 : v 59 := u5x2 (d2638 v h) (neg2 b31) (neg2 b24) (neg2 b5) b61
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b32 : v 32 := u5x0 (d3041 v h) b35 b69 b66 (neg2 b92)
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  have b6 : ¬ v 6 := u4x0 h.g0.c201 (neg2 b8) (neg2 b31) (neg2 b32)
  have b14 : ¬ v 14 := u14x0 (d3042 v h) b46 (neg2 b32) (neg2 b49) (neg2 b31) b66 (neg2 b47) (neg2 b89) b63 b61 (neg2 b92) (neg2 b13) b62 b48
  exact u4x4 h.g3.c702 b6 b63 (neg2 b59) b14

theorem d3101 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 5 ∨ v 66 ∨ ¬ v 13 ∨ v 7 ∨ v 61 ∨ v 62 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b44 : ¬ v 44 := u5x0 (d3018 v h) (neg2 b5) b63 (neg2 b13) b48
  have b47 : v 47 := u4x1 h.g6.c1180 b44 b48 b61
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b49 : ¬ v 49 := u13x0 (d3100 v h) (neg2 b89) (neg2 b5) b66 (neg2 b13) b7 b61 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8) b48
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b59 : v 59 := u6x0 (d1596 v h) b49 (neg2 b5) (neg2 b45) (neg2 b24) (neg2 b68)
  have b6 : ¬ v 6 := u6x0 (d2450 v h) b49 (neg2 b45) (neg2 b92) b66 (neg2 b8)
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b14 : v 14 := u4x3 h.g3.c702 b6 b63 (neg2 b59)
  have b35 : v 35 := u11x3 (d3019 v h) b31 (neg2 b89) (neg2 b65) (neg2 b47) b75 (neg2 b5) b63 b61 b7 b48
  exact u12x12 (d3038 v h) (neg2 b14) (neg2 b35) (neg2 b46) (neg2 b45) b66 (neg2 b47) (neg2 b33) (neg2 b89) b63 (neg2 b92) b7 b62

theorem d3102 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 66 ∨ ¬ v 13 ∨ v 7 ∨ v 61 ∨ v 62 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b44 : ¬ v 44 := u5x0 (d3018 v h) (neg2 b5) b63 (neg2 b13) b48
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b47 : v 47 := u4x1 h.g6.c1180 b44 b48 b61
  have b89 : ¬ v 89 := u12x0 (d3101 v h) (neg2 b5) b66 (neg2 b13) b7 b61 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8) b48
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b45 : v 45 := u5x0 (d2903 v h) b75 (neg2 b88) b63 b48
  have b49 : ¬ v 49 := u4x3 h.g0.c120 (neg2 b5) (neg2 b13) (neg2 b45)
  have b67 : ¬ v 67 := u7x0 (d2904 v h) (neg2 b45) b61 (neg2 b68) b63 (neg2 b5) b48
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b32 : ¬ v 32 := u4x0 h.g2.c499 (neg2 b33) (neg2 b46) (neg2 b47)
  have b69 : v 69 := u7x6 (d2797 v h) (neg2 b33) (neg2 b47) (neg2 b92) (neg2 b45) (neg2 b46) (neg2 b88)
  have b35 : v 35 := u4x3 h.g5.c996 b32 b66 b67
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  exact u3x3 (d1782 v h) (neg2 b13) (neg2 b30) (neg2 b35)

end Cached8101.ThreeBackup
