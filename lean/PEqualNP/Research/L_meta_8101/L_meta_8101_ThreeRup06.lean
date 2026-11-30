import PEqualNP.Research.L_meta_8101.L_meta_8101_ThreeRup05

namespace Cached8101.ThreeBackup

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d3645 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 89 ∨ v 66 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : ¬ v 33 := u3x0 (d3618 v h) b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b45 : v 45 := u6x0 (d3643 v h) b35 (neg2 b89) b66 b63 (neg2 b60)
  have b31 : v 31 := u6x0 (d3644 v h) b35 (neg2 b89) b66 b63 (neg2 b60)
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b34 : ¬ v 34 := u4x1 h.g2.c497 (neg2 b31) (neg2 b45) (neg2 b48)
  exact u4x4 h.g5.c937 b29 b33 b34 b62

theorem d3646 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 75 ∨ ¬ v 89 ∨ v 66 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b35 : v 35 := u5x0 (d3645 v h) (neg2 b89) b66 b63 (neg2 b60)
  have b30 : ¬ v 30 := u3x1 (d1782 v h) (neg2 b13) (neg2 b35)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b6 : v 6 := u5x0 (d3642 v h) (neg2 b89) b66 b63 (neg2 b60)
  have b68 : v 68 := u3x1 (d1849 v h) (neg2 b60) b7
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b49 : ¬ v 49 := u4x0 (d3633 v h) b66 b63 (neg2 b60)
  have b33 : ¬ v 33 := u3x0 (d3618 v h) b63 (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b61 : v 61 := u4x2 (d2979 v h) b30 b71 b33
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b8 : v 8 := u3x2 h.g8.c1439 (neg2 b92) (neg2 b61)
  have b29 : v 29 := u4x0 h.g5.c934 b33 (neg2 b70) b62
  have b74 : ¬ v 74 := u5x0 (d1946 v h) (neg2 b92) (neg2 b89) (neg2 b8) (neg2 b6)
  have b46 : ¬ v 46 := u3x1 (d1827 v h) (neg2 b43) (neg2 b8)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b67 : v 67 := u4x2 h.g6.c1212 b46 b66 b49
  have b54 : v 54 := u8x1 (d3115 v h) b50 (neg2 b6) (neg2 b89) b7 b62 (neg2 b92) (neg2 b8)
  have b42 : v 42 := u8x0 (d3122 v h) (neg2 b73) b72 (neg2 b6) b66 (neg2 b92) b63 (neg2 b8)
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  have b36 : ¬ v 36 := u4x2 h.g2.c468 (neg2 b29) (neg2 b35) (neg2 b42)
  have b40 : ¬ v 40 := u8x1 (d3148 v h) (neg2 b54) (neg2 b42) b78 (neg2 b26) (neg2 b24) (neg2 b89) b63
  exact u4x4 h.g5.c1042 b36 b40 (neg2 b73) b62

theorem d3647 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 89 ∨ v 33 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b30 : ¬ v 30 := u3x1 (d1782 v h) (neg2 b13) (neg2 b35)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b31 : v 31 := u3x2 h.g7.c1416 (neg2 b89) (neg2 b71)
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b59 : v 59 := u4x2 h.g5.c959 b30 b33 (neg2 b71)
  have b14 : ¬ v 14 := u4x1 h.g0.c204 (neg2 b6) (neg2 b31) (neg2 b35)
  have b8 : ¬ v 8 := u6x5 (d3159 v h) (neg2 b32) (neg2 b6) b62 (neg2 b89) b33
  exact u3x3 (d1869 v h) (neg2 b59) b14 b8

theorem d3648 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 66 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b49 : ¬ v 49 := u4x0 (d3633 v h) b66 b63 (neg2 b60)
  have b33 : ¬ v 33 := u3x0 (d3618 v h) b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b6 : v 6 := u5x0 (d3642 v h) (neg2 b89) b66 b63 (neg2 b60)
  have b35 : v 35 := u5x0 (d3645 v h) (neg2 b89) b66 b63 (neg2 b60)
  have b30 : ¬ v 30 := u3x1 (d1782 v h) (neg2 b13) (neg2 b35)
  have b71 : ¬ v 71 := u6x0 (d3647 v h) (neg2 b35) (neg2 b6) (neg2 b89) b33 (neg2 b60)
  have b61 : v 61 := u4x2 (d2979 v h) b30 b71 b33
  have b75 : ¬ v 75 := u6x1 (d3646 v h) b71 (neg2 b89) b66 b63 (neg2 b60)
  have b8 : v 8 := u3x2 h.g8.c1439 (neg2 b92) (neg2 b61)
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  exact u6x6 (d2450 v h) (neg2 b6) b49 (neg2 b45) (neg2 b92) b66 (neg2 b8)

theorem d3649 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 35 ∨ v 66 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u4x0 (d3648 v h) b66 b63 (neg2 b60)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b5 : v 5 := u3x0 (d3526 v h) b89 (neg2 b60)
  have b49 : ¬ v 49 := u4x0 (d3633 v h) b66 b63 (neg2 b60)
  have b33 : ¬ v 33 := u3x0 (d3618 v h) b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b30 : v 30 := u4x0 h.g5.c960 b33 b59 b35
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b44 : ¬ v 44 := u4x2 h.g2.c493 (neg2 b30) (neg2 b34) (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b47 : v 47 := u4x1 h.g6.c1176 b44 b59 b49
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b69 : v 69 := u7x4 (d3409 v h) b31 (neg2 b46) (neg2 b88) (neg2 b92) b63 (neg2 b48)
  have b32 : ¬ v 32 := u4x0 h.g2.c500 (neg2 b34) (neg2 b46) (neg2 b48)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b12 : ¬ v 12 := u5x2 (d3082 v h) b35 b32 b66 (neg2 b92)
  have b65 : v 65 := u3x1 (d1861 v h) b12 b6
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b19 : v 19 := u5x1 (d2216 v h) (neg2 b65) (neg2 b64) (neg2 b30) (neg2 b29)
  exact u4x4 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b46) (neg2 b47)

theorem d3650 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 72 ∨ ¬ v 34 ∨ ¬ v 6 ∨ v 66 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b89 : ¬ v 89 := u4x0 (d3648 v h) b66 b63 (neg2 b60)
  have b5 : v 5 := u3x0 (d3526 v h) b89 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b49 : ¬ v 49 := u4x0 (d3633 v h) b66 b63 (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b75 : ¬ v 75 := u2x1 (d2864 v h) (neg2 b69)
  have b12 : ¬ v 12 := u3x1 (d1817 v h) (neg2 b34) (neg2 b29)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b8 : v 8 := u3x2 (d1872 v h) b14 b12
  exact u9x9 (d3586 v h) b72 (neg2 b46) (neg2 b8) (neg2 b6) (neg2 b88) (neg2 b5) b66 b63 (neg2 b60)

theorem d3651 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 31 ∨ v 35 ∨ v 66 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b89 : ¬ v 89 := u4x0 (d3648 v h) b66 b63 (neg2 b60)
  have b5 : v 5 := u3x0 (d3526 v h) b89 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b6 : v 6 := u5x0 (d3649 v h) b35 b66 b63 (neg2 b60)
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b49 : ¬ v 49 := u4x0 (d3633 v h) b66 b63 (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b69 : ¬ v 69 := u7x0 (d3650 v h) b72 (neg2 b34) (neg2 b6) b66 b63 (neg2 b60)
  have b32 : v 32 := u5x0 (d3041 v h) b35 b69 b66 (neg2 b92)
  have b46 : ¬ v 46 := u7x1 (d3409 v h) b31 (neg2 b88) (neg2 b92) b69 b63 (neg2 b48)
  have b12 : ¬ v 12 := u5x3 (d1587 v h) b46 b66 b49 (neg2 b92)
  have b8 : v 8 := u3x2 (d1872 v h) b14 b12
  have b74 : ¬ v 74 := u7x0 (d3173 v h) (neg2 b6) (neg2 b32) (neg2 b34) (neg2 b92) b63 (neg2 b8)
  have b38 : ¬ v 38 := u8x0 (d2276 v h) b72 (neg2 b8) (neg2 b92) (neg2 b13) (neg2 b5) (neg2 b6) b66
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  exact u3x3 h.g7.c1409 (neg2 b88) (neg2 b73) b38

theorem d3652 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 35 ∨ v 66 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u4x0 (d3648 v h) b66 b63 (neg2 b60)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b49 : ¬ v 49 := u4x0 (d3633 v h) b66 b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b72 : v 72 := u6x0 (d3651 v h) b31 b35 b66 b63 (neg2 b60)
  have b75 : ¬ v 75 := u2x1 (d2504 v h) (neg2 b72)
  have b69 : ¬ v 69 := u2x0 (d3285 v h) (neg2 b72)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  exact u7x7 (d3409 v h) b31 (neg2 b46) (neg2 b88) (neg2 b92) b69 b63 (neg2 b48)

theorem d3653 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 66 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u4x0 (d3648 v h) b66 b63 (neg2 b60)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b5 : v 5 := u3x0 (d3526 v h) b89 (neg2 b60)
  have b33 : ¬ v 33 := u3x0 (d3618 v h) b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b31 : v 31 := u5x0 (d3652 v h) b35 b66 b63 (neg2 b60)
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b59 : v 59 := u4x2 h.g5.c960 b30 b33 b35
  have b32 : v 32 := u5x0 (d3041 v h) b35 b69 b66 (neg2 b92)
  exact u5x5 (d2254 v h) (neg2 b59) (neg2 b60) (neg2 b32) (neg2 b31) (neg2 b88)

theorem d3654 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b33 : ¬ v 33 := u3x0 (d3618 v h) b63 (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b49 : ¬ v 49 := u4x0 (d3633 v h) b66 b63 (neg2 b60)
  have b89 : ¬ v 89 := u4x0 (d3648 v h) b66 b63 (neg2 b60)
  have b5 : v 5 := u3x0 (d3526 v h) b89 (neg2 b60)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b35 : v 35 := u4x0 (d3653 v h) b66 b63 (neg2 b60)
  have b30 : ¬ v 30 := u3x1 (d1782 v h) (neg2 b13) (neg2 b35)
  have b31 : ¬ v 31 := u4x2 h.g0.c78 (neg2 b5) (neg2 b13) (neg2 b35)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b34 : v 34 := u5x1 (d3350 v h) b31 (neg2 b88) b69 b63
  have b32 : v 32 := u7x0 (d2277 v h) (neg2 b92) (neg2 b13) (neg2 b5) (neg2 b88) b69 b66
  have b46 : ¬ v 46 := u7x1 (d3409 v h) b31 (neg2 b88) (neg2 b92) b69 b63 (neg2 b48)
  have b59 : v 59 := u4x3 (d2290 v h) b30 b33 b70
  have b75 : v 75 := u5x1 (d3320 v h) b46 (neg2 b92) b49 b66
  have b6 : v 6 := u3x2 h.g7.c1406 (neg2 b88) (neg2 b59)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b8 : v 8 := u3x2 (d1869 v h) (neg2 b59) b14
  have b74 : ¬ v 74 := u7x0 (d3173 v h) (neg2 b6) (neg2 b32) (neg2 b34) (neg2 b92) b63 (neg2 b8)
  have b38 : ¬ v 38 := u8x0 (d2276 v h) b72 (neg2 b8) (neg2 b92) (neg2 b13) (neg2 b5) (neg2 b6) b66
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  exact u3x3 h.g7.c1409 (neg2 b88) (neg2 b73) b38

theorem d3655 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 35 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b66 : v 66 := u3x0 (d3654 v h) b63 (neg2 b60)
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b33 : ¬ v 33 := u3x0 (d3618 v h) b63 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b34 : v 34 := u4x2 h.g5.c937 b29 b33 b62
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b70 : ¬ v 70 := u4x2 h.g5.c934 b29 b33 b62
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b46 : ¬ v 46 := u4x2 h.g2.c500 (neg2 b32) (neg2 b34) (neg2 b48)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b68 : v 68 := u3x1 (d1849 v h) (neg2 b60) b7
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b5 : v 5 := u3x0 (d3526 v h) b89 (neg2 b60)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b45 : v 45 := u3x2 h.g7.c1410 (neg2 b88) (neg2 b76)
  have b67 : ¬ v 67 := u4x2 h.g4.c890 b24 b63 (neg2 b68)
  have b27 : v 27 := u4x2 h.g4.c893 b24 b63 (neg2 b68)
  have b49 : ¬ v 49 := u4x3 h.g0.c120 (neg2 b5) (neg2 b13) (neg2 b45)
  have b47 : v 47 := u4x1 h.g6.c1230 b46 b67 b49
  have b30 : ¬ v 30 := u4x2 h.g1.c388 (neg2 b23) (neg2 b27) (neg2 b34)
  have b59 : v 59 := u4x2 h.g5.c960 b30 b33 b35
  have b6 : v 6 := u3x2 h.g7.c1406 (neg2 b88) (neg2 b59)
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b8 : v 8 := u3x2 (d1869 v h) (neg2 b59) b14
  have b74 : ¬ v 74 := u7x0 (d3173 v h) (neg2 b6) (neg2 b32) (neg2 b34) (neg2 b92) b63 (neg2 b8)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b38 : v 38 := u3x2 h.g7.c1409 (neg2 b88) (neg2 b73)
  have b41 : ¬ v 41 := u4x1 h.g3.c539 (neg2 b38) (neg2 b45) (neg2 b48)
  have b39 : ¬ v 39 := u4x3 h.g0.c222 (neg2 b6) (neg2 b8) (neg2 b38)
  have b40 : ¬ v 40 := u4x1 h.g3.c538 (neg2 b38) (neg2 b45) (neg2 b47)
  have b42 : ¬ v 42 := u4x3 h.g0.c99 (neg2 b5) (neg2 b13) (neg2 b38)
  exact u4x4 h.g6.c1128 b39 b40 b41 b42

theorem d3656 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b66 : v 66 := u3x0 (d3654 v h) b63 (neg2 b60)
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b33 : ¬ v 33 := u3x0 (d3618 v h) b63 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b34 : v 34 := u4x2 h.g5.c937 b29 b33 b62
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b70 : ¬ v 70 := u4x2 h.g5.c934 b29 b33 b62
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b46 : ¬ v 46 := u4x2 h.g2.c500 (neg2 b32) (neg2 b34) (neg2 b48)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b68 : v 68 := u3x1 (d1849 v h) (neg2 b60) b7
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b89 : v 89 := u4x0 (d3655 v h) b35 b63 (neg2 b60)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b61 : ¬ v 61 := u4x2 (d3135 v h) (neg2 b89) (neg2 b22) (neg2 b68)
  have b31 : v 31 := u5x0 (d1998 v h) (neg2 b89) b35 b69 b63
  have b6 : ¬ v 6 := u3x2 (d1808 v h) (neg2 b22) (neg2 b24)
  have b30 : ¬ v 30 := u4x2 h.g1.c385 (neg2 b23) (neg2 b24) (neg2 b31)
  have b45 : ¬ v 45 := u4x2 h.g2.c497 (neg2 b31) (neg2 b34) (neg2 b48)
  have b59 : v 59 := u4x2 h.g5.c960 b30 b33 b35
  have b49 : v 49 := u5x2 (d2007 v h) b45 b75 (neg2 b89) b63
  have b14 : v 14 := u4x3 h.g3.c702 b6 b63 (neg2 b59)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b47 : v 47 := u4x1 h.g6.c1177 b44 (neg2 b76) b61
  have b39 : v 39 := u13x1 (d3167 v h) (neg2 b49) (neg2 b14) (neg2 b32) (neg2 b31) (neg2 b47) b78 b72 (neg2 b22) b62 (neg2 b89) (neg2 b92) b63
  have b38 : ¬ v 38 := u4x2 h.g2.c474 (neg2 b31) (neg2 b32) (neg2 b39)
  have b41 : ¬ v 41 := u4x3 h.g2.c479 (neg2 b32) (neg2 b34) (neg2 b39)
  have b74 : ¬ v 74 := u3x1 h.g7.c1417 (neg2 b89) b38
  have b42 : v 42 := u4x3 h.g5.c1083 b38 b63 b41
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  exact u6x6 (d2968 v h) (neg2 b42) (neg2 b14) (neg2 b73) (neg2 b49) (neg2 b47) b62

theorem d3657 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b33 : ¬ v 33 := u3x0 (d3618 v h) b63 (neg2 b60)
  have b66 : v 66 := u3x0 (d3654 v h) b63 (neg2 b60)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b70 : ¬ v 70 := u4x2 h.g5.c934 b29 b33 b62
  have b34 : v 34 := u4x2 h.g5.c937 b29 b33 b62
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b46 : ¬ v 46 := u4x2 h.g2.c500 (neg2 b32) (neg2 b34) (neg2 b48)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b35 : v 35 := u3x0 (d3656 v h) b63 (neg2 b60)
  have b49 : ¬ v 49 := u4x3 h.g2.c504 (neg2 b34) (neg2 b35) (neg2 b48)
  have b30 : ¬ v 30 := u3x1 (d1782 v h) (neg2 b13) (neg2 b35)
  have b45 : v 45 := u4x0 h.g6.c1188 b63 (neg2 b76) b49
  have b47 : v 47 := u4x1 h.g6.c1233 b46 (neg2 b76) b49
  have b59 : v 59 := u4x3 (d2290 v h) b30 b33 b70
  have b31 : ¬ v 31 := u4x0 h.g2.c497 (neg2 b34) (neg2 b45) (neg2 b48)
  have b89 : ¬ v 89 := u3x0 h.g7.c1416 (neg2 b71) b31
  have b5 : v 5 := u3x0 (d3526 v h) b89 (neg2 b60)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b6 : v 6 := u3x2 h.g7.c1406 (neg2 b88) (neg2 b59)
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b8 : v 8 := u3x2 (d1869 v h) (neg2 b59) b14
  have b74 : ¬ v 74 := u7x0 (d3173 v h) (neg2 b6) (neg2 b32) (neg2 b34) (neg2 b92) b63 (neg2 b8)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b38 : v 38 := u3x2 h.g7.c1409 (neg2 b88) (neg2 b73)
  have b41 : ¬ v 41 := u4x1 h.g3.c539 (neg2 b38) (neg2 b45) (neg2 b48)
  have b39 : ¬ v 39 := u4x3 h.g0.c222 (neg2 b6) (neg2 b8) (neg2 b38)
  have b40 : ¬ v 40 := u4x1 h.g3.c538 (neg2 b38) (neg2 b45) (neg2 b47)
  have b42 : ¬ v 42 := u4x3 h.g0.c99 (neg2 b5) (neg2 b13) (neg2 b38)
  exact u4x4 h.g6.c1128 b39 b40 b41 b42

theorem d3658 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 49 ∨ v 6 ∨ v 31 ∨ v 35 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b43 : ¬ v 43 := u4x0 (d3267 v h) (neg2 b49) b6 (neg2 b48)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b63 : v 63 := u2x0 (d3657 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b32 : v 32 := u4x0 (d2932 v h) b35 (neg2 b92) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b30 : ¬ v 30 := u5x0 (d3069 v h) (neg2 b18) (neg2 b63) (neg2 b92) (neg2 b13)
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b33 : v 33 := u4x1 h.g5.c990 b31 (neg2 b70) b35
  have b47 : ¬ v 47 := u9x4 (d3076 v h) (neg2 b49) (neg2 b33) b30 (neg2 b18) (neg2 b63) (neg2 b92) b62 b8
  have b77 : v 77 := u4x2 (d1645 v h) b43 b47 b62
  have b59 : v 59 := u4x2 h.g6.c1174 b44 b47 b61
  have b46 : v 46 := u3x2 h.g8.c1443 (neg2 b92) (neg2 b77)
  have b45 : v 45 := u3x2 h.g7.c1418 (neg2 b89) (neg2 b77)
  have b14 : v 14 := u3x0 (d1860 v h) (neg2 b59) b6
  have b52 : ¬ v 52 := u6x0 (d3582 v h) (neg2 b45) (neg2 b46) b66 (neg2 b49) (neg2 b48)
  have b80 : ¬ v 80 := u3x1 h.g7.c1419 (neg2 b89) b52
  have b54 : v 54 := u6x1 (d3059 v h) b80 b78 (neg2 b63) b61 b62
  have b53 : ¬ v 53 := u4x2 h.g3.c520 (neg2 b32) (neg2 b33) (neg2 b54)
  have b56 : v 56 := u5x1 (d2415 v h) b53 b78 b66 (neg2 b92)
  have b39 : v 39 := u7x0 (d3636 v h) (neg2 b56) (neg2 b54) (neg2 b14) b72 b66 (neg2 b60)
  have b42 : ¬ v 42 := u4x1 h.g3.c543 (neg2 b39) (neg2 b46) (neg2 b49)
  have b41 : ¬ v 41 := u4x1 h.g3.c542 (neg2 b39) (neg2 b46) (neg2 b48)
  have b40 : ¬ v 40 := u4x3 h.g2.c478 (neg2 b32) (neg2 b33) (neg2 b39)
  have b36 : ¬ v 36 := u4x2 h.g1.c318 (neg2 b15) (neg2 b18) (neg2 b39)
  exact u4x4 h.g5.c1047 b36 b40 b41 b42

theorem d3659 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 6 ∨ v 31 ∨ v 35 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b63 : v 63 := u2x0 (d3657 v h) (neg2 b60)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b21 : ¬ v 21 := u3x1 (d1770 v h) (neg2 b13) (neg2 b16)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b89 : ¬ v 89 := u6x0 (d3658 v h) (neg2 b49) b6 b31 b35 (neg2 b60)
  have b5 : v 5 := u3x0 (d3526 v h) b89 (neg2 b60)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b45 : ¬ v 45 := u4x2 h.g0.c120 (neg2 b5) (neg2 b13) (neg2 b49)
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b18 : v 18 := u4x0 h.g4.c810 b66 (neg2 b64) b21
  have b47 : v 47 := u6x3 (d1517 v h) b59 b45 b6 b87 b44
  have b30 : ¬ v 30 := u5x0 (d3069 v h) (neg2 b18) (neg2 b63) (neg2 b92) (neg2 b13)
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b33 : v 33 := u4x1 h.g5.c960 b30 b59 b35
  exact u11x11 (d3066 v h) (neg2 b49) b89 (neg2 b33) (neg2 b5) (neg2 b47) (neg2 b63) (neg2 b92) (neg2 b13) b62 b8 (neg2 b60)

theorem d3660 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 39 ∨ ¬ v 14 ∨ ¬ v 33 ∨ ¬ v 32 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b63 : v 63 := u2x0 (d3657 v h) (neg2 b60)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b53 : ¬ v 53 := u4x2 h.g3.c520 (neg2 b32) (neg2 b33) (neg2 b54)
  have b56 : ¬ v 56 := u7x1 (d3636 v h) b39 (neg2 b54) (neg2 b14) b72 b66 (neg2 b60)
  exact u5x5 (d2415 v h) b53 b56 b78 b66 (neg2 b92)

theorem d3661 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 45 ∨ ¬ v 89 ∨ ¬ v 46 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b52 : v 52 := u3x2 h.g7.c1419 (neg2 b89) (neg2 b80)
  have b53 : v 53 := u3x2 h.g8.c1444 (neg2 b92) (neg2 b80)
  exact u4x4 h.g3.c579 (neg2 b45) (neg2 b46) (neg2 b52) (neg2 b53)

theorem d3662 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 33 ∨ ¬ v 46 ∨ v 6 ∨ ¬ v 32 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : ¬ v 47 := u4x3 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b46)
  have b63 : v 63 := u2x0 (d3657 v h) (neg2 b60)
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b30 : ¬ v 30 := u5x0 (d3069 v h) (neg2 b18) (neg2 b63) (neg2 b92) (neg2 b13)
  have b44 : ¬ v 44 := u4x2 h.g1.c344 (neg2 b16) (neg2 b18) (neg2 b46)
  have b43 : ¬ v 43 := u4x2 h.g1.c339 (neg2 b15) (neg2 b18) (neg2 b46)
  have b59 : v 59 := u6x0 (d2173 v h) (neg2 b32) b61 b30 b44 (neg2 b46)
  have b77 : v 77 := u4x2 (d1645 v h) b43 b47 b62
  have b14 : v 14 := u3x0 (d1860 v h) (neg2 b59) b6
  have b45 : v 45 := u3x2 h.g7.c1418 (neg2 b89) (neg2 b77)
  have b80 : ¬ v 80 := u5x0 (d3661 v h) (neg2 b45) (neg2 b89) (neg2 b46) (neg2 b92)
  have b54 : v 54 := u6x1 (d3059 v h) b80 b78 (neg2 b63) b61 b62
  have b39 : v 39 := u6x1 (d3660 v h) (neg2 b54) (neg2 b14) (neg2 b33) (neg2 b32) (neg2 b60)
  have b41 : ¬ v 41 := u4x1 h.g3.c542 (neg2 b39) (neg2 b46) (neg2 b48)
  have b40 : ¬ v 40 := u4x3 h.g2.c478 (neg2 b32) (neg2 b33) (neg2 b39)
  have b36 : ¬ v 36 := u4x2 h.g1.c318 (neg2 b15) (neg2 b18) (neg2 b39)
  exact u4x4 h.g5.c1045 b36 b40 b41 b62

theorem d3663 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 31 ∨ v 35 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b63 : v 63 := u2x0 (d3657 v h) (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b32 : v 32 := u4x0 (d2932 v h) b35 (neg2 b92) (neg2 b63)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b21 : ¬ v 21 := u3x1 (d1770 v h) (neg2 b13) (neg2 b16)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b49 : ¬ v 49 := u5x0 (d3659 v h) b6 b31 b35 (neg2 b60)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b34 : ¬ v 34 := u4x1 h.g2.c500 (neg2 b32) (neg2 b46) (neg2 b48)
  have b33 : v 33 := u4x1 h.g5.c993 b31 b34 b35
  have b47 : ¬ v 47 := u4x3 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b46)
  have b89 : ¬ v 89 := u6x0 (d3662 v h) (neg2 b33) (neg2 b46) b6 (neg2 b32) (neg2 b60)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b18 : v 18 := u4x0 h.g4.c810 b66 (neg2 b64) b21
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  exact u4x4 h.g1.c344 (neg2 b16) (neg2 b18) (neg2 b44) (neg2 b46)

theorem d3664 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 49 ∨ v 31 ∨ v 35 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u4x0 (d3663 v h) b31 b35 (neg2 b60)
  have b63 : v 63 := u2x0 (d3657 v h) (neg2 b60)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b30 : ¬ v 30 := u5x0 (d3069 v h) (neg2 b18) (neg2 b63) (neg2 b92) (neg2 b13)
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b33 : v 33 := u4x1 h.g5.c990 b31 (neg2 b70) b35
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b47 : ¬ v 47 := u9x4 (d3076 v h) (neg2 b49) (neg2 b33) b30 (neg2 b18) (neg2 b63) (neg2 b92) b62 b8
  exact u6x6 (d3629 v h) b47 b43 (neg2 b6) (neg2 b89) (neg2 b49) (neg2 b60)

theorem d3665 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 47 ∨ v 45 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b63 : v 63 := u2x0 (d3657 v h) (neg2 b60)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b21 : ¬ v 21 := u3x1 (d1770 v h) (neg2 b13) (neg2 b16)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b64 : ¬ v 64 := u4x2 h.g4.c819 b18 (neg2 b63) b21
  exact u4x4 h.g6.c1201 b45 b47 b64 b65

theorem d3666 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 14 ∨ v 45 ∨ v 44 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b63 : v 63 := u2x0 (d3657 v h) (neg2 b60)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b18 : v 18 := u4x0 (d3665 v h) b47 b45 (neg2 b60)
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b59 : ¬ v 59 := u3x0 (d1869 v h) b14 b8
  exact u4x4 h.g6.c1174 b44 b47 b59 b61

theorem d3667 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 89 ∨ ¬ v 49 ∨ ¬ v 6 ∨ ¬ v 32 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b5 : v 5 := u3x0 (d3526 v h) b89 (neg2 b60)
  have b45 : ¬ v 45 := u4x2 h.g0.c120 (neg2 b5) (neg2 b13) (neg2 b49)
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b47 : v 47 := u5x0 (d3666 v h) b14 b45 b44 (neg2 b60)
  have b63 : v 63 := u2x0 (d3657 v h) (neg2 b60)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b21 : ¬ v 21 := u3x1 (d1770 v h) (neg2 b13) (neg2 b16)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b8 : v 8 := u11x9 (d3066 v h) (neg2 b49) b89 (neg2 b33) (neg2 b5) (neg2 b47) (neg2 b63) (neg2 b92) (neg2 b13) b62 (neg2 b60)
  have b38 : ¬ v 38 := u8x0 (d2276 v h) b72 (neg2 b8) (neg2 b92) (neg2 b13) (neg2 b5) (neg2 b6) b66
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b64 : ¬ v 64 := u4x2 h.g4.c819 b18 (neg2 b63) b21
  have b40 : v 40 := u4x1 h.g6.c1093 b38 b64 b65
  have b42 : ¬ v 42 := u4x1 h.g3.c545 (neg2 b40) (neg2 b47) (neg2 b49)
  have b39 : ¬ v 39 := u4x2 h.g2.c478 (neg2 b32) (neg2 b33) (neg2 b40)
  exact u5x5 (d2396 v h) b39 b42 b66 b72 (neg2 b92)

theorem d3668 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 31 ∨ v 35 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : v 6 := u4x0 (d3663 v h) b31 b35 (neg2 b60)
  have b63 : v 63 := u2x0 (d3657 v h) (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b32 : v 32 := u4x0 (d2932 v h) b35 (neg2 b92) (neg2 b63)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b21 : ¬ v 21 := u3x1 (d1770 v h) (neg2 b13) (neg2 b16)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b89 : ¬ v 89 := u5x0 (d3664 v h) (neg2 b49) b31 b35 (neg2 b60)
  have b5 : v 5 := u3x0 (d3526 v h) b89 (neg2 b60)
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b33 : ¬ v 33 := u6x0 (d3667 v h) b89 (neg2 b49) (neg2 b6) (neg2 b32) (neg2 b60)
  have b64 : v 64 := u4x2 h.g5.c987 b31 b33 b35
  have b18 : v 18 := u4x0 h.g4.c810 b66 (neg2 b64) b21
  have b30 : ¬ v 30 := u5x0 (d3069 v h) (neg2 b18) (neg2 b63) (neg2 b92) (neg2 b13)
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b59 : v 59 := u4x2 h.g5.c960 b30 b33 b35
  exact u3x3 (d1869 v h) (neg2 b59) b14 b8

theorem d3669 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 33 ∨ v 49 ∨ ¬ v 32 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b63 : v 63 := u2x0 (d3657 v h) (neg2 b60)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b47 : ¬ v 47 := u4x3 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b46)
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b44 : ¬ v 44 := u4x2 h.g1.c344 (neg2 b16) (neg2 b18) (neg2 b46)
  have b43 : ¬ v 43 := u4x2 h.g1.c339 (neg2 b15) (neg2 b18) (neg2 b46)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b59 : v 59 := u4x2 h.g6.c1176 b44 b47 b49
  have b77 : v 77 := u4x2 (d1645 v h) b43 b47 b62
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b45 : v 45 := u3x2 h.g7.c1418 (neg2 b89) (neg2 b77)
  have b80 : ¬ v 80 := u5x0 (d3661 v h) (neg2 b45) (neg2 b89) (neg2 b46) (neg2 b92)
  have b54 : v 54 := u6x1 (d3059 v h) b80 b78 (neg2 b63) b61 b62
  have b39 : v 39 := u6x1 (d3660 v h) (neg2 b54) (neg2 b14) (neg2 b33) (neg2 b32) (neg2 b60)
  have b41 : ¬ v 41 := u4x1 h.g3.c542 (neg2 b39) (neg2 b46) (neg2 b48)
  have b40 : ¬ v 40 := u4x3 h.g2.c478 (neg2 b32) (neg2 b33) (neg2 b39)
  have b36 : ¬ v 36 := u4x2 h.g1.c318 (neg2 b15) (neg2 b18) (neg2 b39)
  exact u4x4 h.g5.c1045 b36 b40 b41 b62

theorem d3670 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 14 ∨ v 47 ∨ ¬ v 46 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b63 : v 63 := u2x0 (d3657 v h) (neg2 b60)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b18 : v 18 := u4x0 (d3665 v h) b47 b45 (neg2 b60)
  have b44 : v 44 := u5x3 (d3666 v h) b47 b14 b45 (neg2 b60)
  exact u4x4 h.g1.c344 (neg2 b16) (neg2 b18) (neg2 b44) (neg2 b46)

theorem d3671 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 35 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b63 : v 63 := u2x0 (d3657 v h) (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b32 : v 32 := u4x0 (d2932 v h) b35 (neg2 b92) (neg2 b63)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b6 : v 6 := u4x0 (d3663 v h) b31 b35 (neg2 b60)
  have b49 : ¬ v 49 := u4x0 (d3668 v h) b31 b35 (neg2 b60)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b34 : ¬ v 34 := u4x1 h.g2.c500 (neg2 b32) (neg2 b46) (neg2 b48)
  have b33 : v 33 := u4x1 h.g5.c993 b31 b34 b35
  have b47 : ¬ v 47 := u4x3 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b46)
  have b89 : ¬ v 89 := u5x0 (d3669 v h) (neg2 b33) b49 (neg2 b32) (neg2 b60)
  have b5 : v 5 := u3x0 (d3526 v h) b89 (neg2 b60)
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b45 : v 45 := u5x0 (d3670 v h) b14 b47 (neg2 b46) (neg2 b60)
  have b8 : ¬ v 8 := u4x1 h.g1.c243 (neg2 b6) (neg2 b45) (neg2 b46)
  have b12 : ¬ v 12 := u4x1 h.g1.c245 (neg2 b6) (neg2 b45) (neg2 b48)
  exact u3x3 (d1872 v h) b14 b12 b8

theorem d3672 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 6 ∨ ¬ v 89 ∨ ¬ v 49 ∨ ¬ v 32 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b63 : v 63 := u2x0 (d3657 v h) (neg2 b60)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b30 : ¬ v 30 := u5x0 (d3069 v h) (neg2 b18) (neg2 b63) (neg2 b92) (neg2 b13)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b46 : ¬ v 46 := u6x2 (d3662 v h) (neg2 b89) (neg2 b33) b6 (neg2 b32) (neg2 b60)
  have b47 : ¬ v 47 := u9x4 (d3076 v h) (neg2 b49) (neg2 b33) b30 (neg2 b18) (neg2 b63) (neg2 b92) b62 b8
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  exact u4x4 (d1645 v h) b43 b47 b77 b62

theorem d3673 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 89 ∨ ¬ v 49 ∨ v 35 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b63 : v 63 := u2x0 (d3657 v h) (neg2 b60)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b30 : ¬ v 30 := u5x0 (d3069 v h) (neg2 b18) (neg2 b63) (neg2 b92) (neg2 b13)
  have b32 : v 32 := u4x0 (d2932 v h) b35 (neg2 b92) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b33 : ¬ v 33 := u6x0 (d3672 v h) b6 (neg2 b89) (neg2 b49) (neg2 b32) (neg2 b60)
  have b34 : v 34 := u4x2 h.g5.c966 b30 b33 b35
  have b59 : v 59 := u4x2 h.g5.c960 b30 b33 b35
  have b47 : v 47 := u6x0 (d2325 v h) b62 (neg2 b92) (neg2 b34) (neg2 b32) b43
  have b54 : v 54 := u9x0 (d3071 v h) (neg2 b32) (neg2 b34) (neg2 b18) (neg2 b63) b61 (neg2 b92) b7 b62
  have b14 : v 14 := u3x0 (d1860 v h) (neg2 b59) b6
  exact u13x13 (d3078 v h) (neg2 b49) (neg2 b54) (neg2 b32) (neg2 b14) (neg2 b34) (neg2 b18) b78 (neg2 b47) b72 b66 (neg2 b15) (neg2 b92) b62

theorem d3674 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 49 ∨ v 35 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b63 : v 63 := u2x0 (d3657 v h) (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b32 : v 32 := u4x0 (d2932 v h) b35 (neg2 b92) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b30 : ¬ v 30 := u5x0 (d3069 v h) (neg2 b18) (neg2 b63) (neg2 b92) (neg2 b13)
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b6 : v 6 := u5x0 (d3673 v h) (neg2 b89) (neg2 b49) b35 (neg2 b60)
  have b47 : v 47 := u6x0 (d3629 v h) b43 (neg2 b6) (neg2 b89) (neg2 b49) (neg2 b60)
  have b33 : ¬ v 33 := u9x1 (d3076 v h) (neg2 b49) b30 (neg2 b18) (neg2 b47) (neg2 b63) (neg2 b92) b62 b8
  have b34 : v 34 := u4x2 h.g5.c966 b30 b33 b35
  have b59 : v 59 := u4x2 h.g5.c960 b30 b33 b35
  have b54 : v 54 := u9x0 (d3071 v h) (neg2 b32) (neg2 b34) (neg2 b18) (neg2 b63) b61 (neg2 b92) b7 b62
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  exact u13x13 (d3078 v h) (neg2 b49) (neg2 b54) (neg2 b32) (neg2 b14) (neg2 b34) (neg2 b18) b78 (neg2 b47) b72 b66 (neg2 b15) (neg2 b92) b62

theorem d3675 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 49 ∨ v 35 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b31 : v 31 := u3x0 (d3671 v h) b35 (neg2 b60)
  have b89 : ¬ v 89 := u4x0 (d3674 v h) (neg2 b49) b35 (neg2 b60)
  have b5 : v 5 := u3x0 (d3526 v h) b89 (neg2 b60)
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b45 : ¬ v 45 := u4x2 h.g0.c120 (neg2 b5) (neg2 b13) (neg2 b49)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b63 : v 63 := u2x0 (d3657 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b32 : v 32 := u4x0 (d2932 v h) b35 (neg2 b92) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b21 : ¬ v 21 := u3x1 (d1770 v h) (neg2 b13) (neg2 b16)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b59 : ¬ v 59 := u5x0 (d2254 v h) (neg2 b60) (neg2 b32) (neg2 b31) (neg2 b88)
  have b18 : v 18 := u4x0 h.g4.c810 b66 (neg2 b64) b21
  have b47 : v 47 := u6x3 (d1517 v h) b59 b45 b6 b87 b44
  have b33 : v 33 := u4x1 h.g5.c960 b30 b59 b35
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  exact u9x9 (d3076 v h) (neg2 b49) (neg2 b33) b30 (neg2 b18) (neg2 b47) (neg2 b63) (neg2 b92) b62 b8

theorem d3676 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 35 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b31 : v 31 := u3x0 (d3671 v h) b35 (neg2 b60)
  have b63 : v 63 := u2x0 (d3657 v h) (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b32 : v 32 := u4x0 (d2932 v h) b35 (neg2 b92) (neg2 b63)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b89 : ¬ v 89 := u4x0 (d3674 v h) (neg2 b49) b35 (neg2 b60)
  have b5 : v 5 := u3x0 (d3526 v h) b89 (neg2 b60)
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  have b6 : v 6 := u4x0 (d3675 v h) (neg2 b49) b35 (neg2 b60)
  have b8 : ¬ v 8 := u4x1 h.g0.c201 (neg2 b6) (neg2 b31) (neg2 b32)
  have b33 : ¬ v 33 := u6x0 (d3667 v h) b89 (neg2 b49) (neg2 b6) (neg2 b32) (neg2 b60)
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b59 : v 59 := u4x2 h.g5.c960 b30 b33 b35
  exact u3x3 (d1869 v h) (neg2 b59) b14 b8

theorem d3677 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b63 : v 63 := u2x0 (d3657 v h) (neg2 b60)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b32 : v 32 := u4x0 (d2932 v h) b35 (neg2 b92) (neg2 b63)
  have b31 : v 31 := u3x0 (d3671 v h) b35 (neg2 b60)
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b49 : ¬ v 49 := u3x0 (d3676 v h) b35 (neg2 b60)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b45 : ¬ v 45 := u4x2 h.g2.c495 (neg2 b31) (neg2 b32) (neg2 b46)
  have b34 : ¬ v 34 := u4x1 h.g2.c500 (neg2 b32) (neg2 b46) (neg2 b48)
  have b33 : v 33 := u4x1 h.g5.c939 b29 b34 b35
  have b47 : ¬ v 47 := u4x3 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b46)
  have b89 : ¬ v 89 := u5x0 (d3669 v h) (neg2 b33) b49 (neg2 b32) (neg2 b60)
  have b18 : v 18 := u4x0 (d3665 v h) b47 b45 (neg2 b60)
  have b14 : v 14 := u5x1 (d3670 v h) b45 b47 (neg2 b46) (neg2 b60)
  have b5 : v 5 := u3x0 (d3526 v h) b89 (neg2 b60)
  have b44 : ¬ v 44 := u4x2 h.g1.c344 (neg2 b16) (neg2 b18) (neg2 b46)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b14)
  have b59 : v 59 := u4x2 h.g6.c1176 b44 b47 b49
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : ¬ v 88 := u5x4 (d2254 v h) (neg2 b59) (neg2 b60) (neg2 b32) (neg2 b31)
  exact u3x3 h.g7.c1395 b87 b88 b89

theorem d3678 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 49 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b35 : v 35 := u2x0 (d3677 v h) (neg2 b60)
  have b34 : ¬ v 34 := u4x0 h.g2.c504 (neg2 b35) (neg2 b48) (neg2 b49)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b30 : ¬ v 30 := u3x1 (d1782 v h) (neg2 b13) (neg2 b35)
  have b63 : v 63 := u2x0 (d3657 v h) (neg2 b60)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b33 : v 33 := u4x1 h.g5.c964 b30 b34 b61
  have b47 : ¬ v 47 := u9x4 (d3076 v h) (neg2 b49) (neg2 b33) b30 (neg2 b18) (neg2 b63) (neg2 b92) b62 b8
  have b59 : v 59 := u4x2 h.g6.c1174 b44 b47 b61
  have b6 : ¬ v 6 := u6x2 (d3629 v h) b47 b43 (neg2 b89) (neg2 b49) (neg2 b60)
  have b77 : v 77 := u4x2 (d1645 v h) b43 b47 b62
  have b14 : v 14 := u3x0 (d1860 v h) (neg2 b59) b6
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b46 : v 46 := u3x2 h.g8.c1443 (neg2 b92) (neg2 b77)
  have b45 : v 45 := u3x2 h.g7.c1418 (neg2 b89) (neg2 b77)
  have b42 : ¬ v 42 := u9x1 (d2619 v h) (neg2 b33) (neg2 b48) (neg2 b35) (neg2 b49) (neg2 b92) b61 (neg2 b14) b87
  have b39 : v 39 := u8x1 (d2988 v h) b72 (neg2 b14) (neg2 b35) b66 (neg2 b33) (neg2 b92) b62
  have b80 : ¬ v 80 := u5x0 (d3661 v h) (neg2 b45) (neg2 b89) (neg2 b46) (neg2 b92)
  have b38 : ¬ v 38 := u4x0 h.g3.c537 (neg2 b39) (neg2 b45) (neg2 b46)
  have b41 : ¬ v 41 := u4x1 h.g3.c542 (neg2 b39) (neg2 b46) (neg2 b48)
  have b54 : v 54 := u6x1 (d3059 v h) b80 b78 (neg2 b63) b61 b62
  have b40 : v 40 := u4x1 h.g6.c1101 b38 b41 b42
  have b56 : ¬ v 56 := u4x3 h.g3.c524 (neg2 b33) (neg2 b35) (neg2 b54)
  have b53 : ¬ v 53 := u4x2 h.g3.c562 (neg2 b39) (neg2 b40) (neg2 b54)
  exact u5x5 (d2415 v h) b53 b56 b78 b66 (neg2 b92)

theorem d3679 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b35 : v 35 := u2x0 (d3677 v h) (neg2 b60)
  have b30 : ¬ v 30 := u3x1 (d1782 v h) (neg2 b13) (neg2 b35)
  have b63 : v 63 := u2x0 (d3657 v h) (neg2 b60)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b34 : ¬ v 34 := u4x0 h.g2.c504 (neg2 b35) (neg2 b48) (neg2 b49)
  have b89 : ¬ v 89 := u3x0 (d3678 v h) (neg2 b49) (neg2 b60)
  have b5 : v 5 := u3x0 (d3526 v h) b89 (neg2 b60)
  have b31 : ¬ v 31 := u4x2 h.g0.c78 (neg2 b5) (neg2 b13) (neg2 b35)
  have b45 : ¬ v 45 := u4x2 h.g0.c120 (neg2 b5) (neg2 b13) (neg2 b49)
  have b88 : ¬ v 88 := u6x1 (d3632 v h) (neg2 b35) (neg2 b5) (neg2 b49) b66 (neg2 b60)
  have b87 : v 87 := u3x0 h.g7.c1395 b88 b89
  have b6 : v 6 := u2x1 (d1886 v h) (neg2 b87)
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b47 : v 47 := u5x0 (d3666 v h) b14 b45 b44 (neg2 b60)
  have b33 : ¬ v 33 := u4x0 h.g2.c503 (neg2 b35) (neg2 b47) (neg2 b49)
  have b61 : v 61 := u4x3 h.g5.c964 b30 b33 b34
  have b65 : v 65 := u4x3 h.g5.c991 b31 b33 b34
  have b8 : v 8 := u3x2 h.g8.c1439 (neg2 b92) (neg2 b61)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  exact u3x3 (d1803 v h) (neg2 b15) (neg2 b18) (neg2 b8)

theorem d3682 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 18 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b63 : v 63 := u2x0 (d3657 v h) (neg2 b60)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b49 : ¬ v 49 := u2x0 (d3679 v h) (neg2 b60)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b35 : v 35 := u2x0 (d3677 v h) (neg2 b60)
  have b29 : ¬ v 29 := u7x6 (d2179 v h) (neg2 b92) (neg2 b46) b7 (neg2 b35) (neg2 b15) (neg2 b18)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b30 : ¬ v 30 := u3x1 (d1782 v h) (neg2 b13) (neg2 b35)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b34 : v 34 := u4x2 h.g5.c937 b29 b33 b62
  have b71 : v 71 := u4x1 (d2979 v h) b30 b61 b33
  have b32 : ¬ v 32 := u4x0 h.g2.c500 (neg2 b34) (neg2 b46) (neg2 b48)
  exact u3x3 h.g8.c1441 (neg2 b92) (neg2 b71) b32

theorem d3683 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 89 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b33 : v 33 := u3x0 (d3682 v h) (neg2 b18) (neg2 b60)
  have b63 : v 63 := u2x0 (d3657 v h) (neg2 b60)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b49 : ¬ v 49 := u2x0 (d3679 v h) (neg2 b60)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b43 : ¬ v 43 := u4x2 h.g1.c339 (neg2 b15) (neg2 b18) (neg2 b46)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b44 : ¬ v 44 := u4x2 h.g1.c344 (neg2 b16) (neg2 b18) (neg2 b46)
  have b35 : v 35 := u2x0 (d3677 v h) (neg2 b60)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b59 : v 59 := u4x2 h.g6.c1176 b44 b47 b49
  have b77 : v 77 := u4x2 (d1645 v h) b43 b47 b62
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b45 : v 45 := u3x2 h.g7.c1418 (neg2 b89) (neg2 b77)
  have b39 : v 39 := u8x1 (d2988 v h) b72 (neg2 b14) (neg2 b35) b66 (neg2 b33) (neg2 b92) b62
  have b80 : ¬ v 80 := u5x0 (d3661 v h) (neg2 b45) (neg2 b89) (neg2 b46) (neg2 b92)
  have b41 : ¬ v 41 := u4x1 h.g3.c542 (neg2 b39) (neg2 b46) (neg2 b48)
  have b36 : ¬ v 36 := u4x2 h.g1.c318 (neg2 b15) (neg2 b18) (neg2 b39)
  have b54 : v 54 := u6x1 (d3059 v h) b80 b78 (neg2 b63) b61 b62
  have b40 : v 40 := u4x1 h.g5.c1045 b36 b41 b62
  have b56 : ¬ v 56 := u4x3 h.g3.c524 (neg2 b33) (neg2 b35) (neg2 b54)
  have b53 : ¬ v 53 := u4x2 h.g3.c562 (neg2 b39) (neg2 b40) (neg2 b54)
  exact u5x5 (d2415 v h) b53 b56 b78 b66 (neg2 b92)

theorem d3684 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b63 : v 63 := u2x0 (d3657 v h) (neg2 b60)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b49 : ¬ v 49 := u2x0 (d3679 v h) (neg2 b60)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b35 : v 35 := u2x0 (d3677 v h) (neg2 b60)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b33 : v 33 := u3x0 (d3682 v h) (neg2 b18) (neg2 b60)
  have b47 : v 47 := u3x0 (d3683 v h) (neg2 b89) (neg2 b60)
  have b39 : ¬ v 39 := u7x0 (d2176 v h) (neg2 b48) (neg2 b47) (neg2 b46) b62 (neg2 b18) (neg2 b15)
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b42 : v 42 := u5x1 (d2396 v h) b39 b66 b72 (neg2 b92)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b40 : ¬ v 40 := u4x2 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b42)
  have b37 : ¬ v 37 := u3x0 (d1788 v h) (neg2 b42) (neg2 b13)
  exact u4x4 h.g5.c1069 b37 b40 (neg2 b73) b61

theorem d3685 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 33 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b89 : ¬ v 89 := u2x0 (d3684 v h) (neg2 b60)
  have b5 : v 5 := u3x0 (d3526 v h) b89 (neg2 b60)
  have b63 : v 63 := u2x0 (d3657 v h) (neg2 b60)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b49 : ¬ v 49 := u2x0 (d3679 v h) (neg2 b60)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b21 : ¬ v 21 := u3x1 (d1770 v h) (neg2 b13) (neg2 b16)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b32 : v 32 := u7x0 (d2277 v h) (neg2 b92) (neg2 b13) (neg2 b5) (neg2 b88) b69 b66
  have b18 : v 18 := u4x0 h.g4.c810 b66 (neg2 b64) b21
  have b47 : ¬ v 47 := u4x3 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b46)
  have b44 : ¬ v 44 := u4x2 h.g1.c344 (neg2 b16) (neg2 b18) (neg2 b46)
  exact u4x4 h.g6.c1176 b44 b47 b59 b49

theorem d3686 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 6 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b89 : ¬ v 89 := u2x0 (d3684 v h) (neg2 b60)
  have b5 : v 5 := u3x0 (d3526 v h) b89 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b63 : v 63 := u2x0 (d3657 v h) (neg2 b60)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b49 : ¬ v 49 := u2x0 (d3679 v h) (neg2 b60)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b8 : ¬ v 8 := u4x1 h.g1.c243 (neg2 b6) (neg2 b45) (neg2 b46)
  have b12 : ¬ v 12 := u4x1 h.g1.c245 (neg2 b6) (neg2 b45) (neg2 b48)
  exact u3x3 (d1872 v h) b14 b12 b8

theorem d3687 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 33 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b89 : ¬ v 89 := u2x0 (d3684 v h) (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b63 : v 63 := u2x0 (d3657 v h) (neg2 b60)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b49 : ¬ v 49 := u2x0 (d3679 v h) (neg2 b60)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b5 : v 5 := u3x0 (d3526 v h) b89 (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b6 : v 6 := u3x0 (d3685 v h) (neg2 b33) (neg2 b60)
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b45 : ¬ v 45 := u3x0 (d3686 v h) (neg2 b6) (neg2 b60)
  have b47 : v 47 := u5x2 (d3670 v h) b45 b14 (neg2 b46) (neg2 b60)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b32 : ¬ v 32 := u4x0 h.g2.c499 (neg2 b33) (neg2 b46) (neg2 b47)
  have b88 : ¬ v 88 := u6x3 (d3548 v h) b32 b34 b66 (neg2 b5) (neg2 b60)
  have b87 : v 87 := u3x0 h.g7.c1395 b88 b89
  have b35 : v 35 := u2x0 (d3677 v h) (neg2 b60)
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b54 : ¬ v 54 := u8x0 (d3064 v h) (neg2 b35) (neg2 b46) (neg2 b33) b78 (neg2 b47) b66 (neg2 b92)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b80 : v 80 := u6x0 (d3059 v h) b54 b78 (neg2 b63) b61 b62
  have b53 : ¬ v 53 := u8x4 (d1628 v h) (neg2 b87) (neg2 b60) b54 b61 b8 (neg2 b18) b66
  exact u3x3 h.g8.c1444 (neg2 b92) (neg2 b80) b53

theorem d3688 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b89 : ¬ v 89 := u2x0 (d3684 v h) (neg2 b60)
  have b5 : v 5 := u3x0 (d3526 v h) b89 (neg2 b60)
  have b63 : v 63 := u2x0 (d3657 v h) (neg2 b60)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b49 : ¬ v 49 := u2x0 (d3679 v h) (neg2 b60)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b35 : v 35 := u2x0 (d3677 v h) (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b21 : ¬ v 21 := u3x1 (d1770 v h) (neg2 b13) (neg2 b16)
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b6 : v 6 := u3x0 (d3685 v h) (neg2 b33) (neg2 b60)
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b45 : ¬ v 45 := u3x0 (d3686 v h) (neg2 b6) (neg2 b60)
  have b47 : v 47 := u5x2 (d3670 v h) b45 b14 (neg2 b46) (neg2 b60)
  have b54 : ¬ v 54 := u8x0 (d3064 v h) (neg2 b35) (neg2 b46) (neg2 b33) b78 (neg2 b47) b66 (neg2 b92)
  have b18 : ¬ v 18 := u3x0 (d3687 v h) (neg2 b33) (neg2 b60)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b64 : ¬ v 64 := u4x2 h.g4.c819 b18 (neg2 b63) b21
  have b20 : v 20 := u4x2 h.g4.c813 b18 b66 b21
  have b52 : v 52 := u4x0 h.g7.c1309 b54 b64 b65
  have b12 : ¬ v 12 := u3x1 (d1805 v h) (neg2 b20) (neg2 b15)
  have b50 : ¬ v 50 := u3x2 (d1832 v h) (neg2 b52) (neg2 b6)
  have b8 : v 8 := u3x2 (d1872 v h) b14 b12
  have b53 : v 53 := u5x2 (d2342 v h) (neg2 b92) b7 b50 b54
  exact u4x4 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b52) (neg2 b53)

theorem d3689 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b63 : v 63 := u2x0 (d3657 v h) (neg2 b60)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b21 : ¬ v 21 := u3x1 (d1770 v h) (neg2 b13) (neg2 b16)
  have b35 : v 35 := u2x0 (d3677 v h) (neg2 b60)
  have b89 : ¬ v 89 := u2x0 (d3684 v h) (neg2 b60)
  have b5 : v 5 := u3x0 (d3526 v h) b89 (neg2 b60)
  have b31 : ¬ v 31 := u4x2 h.g0.c78 (neg2 b5) (neg2 b13) (neg2 b35)
  have b33 : ¬ v 33 := u2x0 (d3688 v h) (neg2 b60)
  have b18 : ¬ v 18 := u3x1 (d3682 v h) b33 (neg2 b60)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b64 : ¬ v 64 := u4x2 h.g4.c819 b18 (neg2 b63) b21
  exact u4x4 h.g5.c985 b31 b33 b64 b65

theorem d3690 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected z)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  exact u2x2 (d3689 v h) b7 (neg2 b60)

theorem d3692 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 48 ∨ ¬ v 49 ∨ v 63 ∨ v 47 ∨ v 66 ∨ v 61 ∨ ¬ v 89 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b43 : ¬ v 43 := u3x0 (d1830 v h) (neg2 b49) (neg2 b14)
  have b62 : v 62 := u4x3 h.g6.c1147 b43 b47 b60
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  exact u10x10 (d3081 v h) (neg2 b14) b47 b66 b61 (neg2 b7) (neg2 b5) (neg2 b33) (neg2 b92) b63 b48

theorem d3693 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 49 ∨ v 63 ∨ v 47 ∨ v 66 ∨ v 6 ∨ ¬ v 89 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b14 : ¬ v 14 := u10x0 (d3692 v h) b48 (neg2 b49) b63 b47 b66 b61 (neg2 b89) (neg2 b33) (neg2 b92)
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b32 : v 32 := u5x1 (d3082 v h) b35 (neg2 b12) b66 (neg2 b92)
  have b7 : ¬ v 7 := u6x5 (d2861 v h) (neg2 b18) (neg2 b32) (neg2 b65) b59 (neg2 b33)
  have b19 : ¬ v 19 := u4x1 h.g1.c310 (neg2 b18) (neg2 b32) (neg2 b33)
  have b62 : ¬ v 62 := u3x1 h.g8.c1438 (neg2 b92) b7
  have b15 : v 15 := u4x0 h.g4.c769 b19 b60 b62
  have b16 : v 16 := u4x0 h.g4.c797 b19 b59 (neg2 b65)
  exact u6x6 (d3057 v h) b47 (neg2 b16) (neg2 b15) b61 b62 b48

theorem d3694 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 63 ∨ ¬ v 92 ∨ v 47 ∨ v 66 ∨ v 6 ∨ ¬ v 89 ∨ v 35 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b48 : v 48 := u10x0 (d3693 v h) (neg2 b49) b63 b47 b66 b6 (neg2 b89) b35 (neg2 b33) (neg2 b92)
  have b43 : ¬ v 43 := u4x0 (d3267 v h) (neg2 b49) b6 (neg2 b48)
  have b62 : v 62 := u4x3 h.g6.c1147 b43 b47 b60
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  have b8 : v 8 := u9x1 (d3246 v h) (neg2 b92) (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  exact u9x9 (d3287 v h) b47 (neg2 b8) (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)

theorem d3695 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 49 ∨ v 63 ∨ v 47 ∨ v 66 ∨ v 61 ∨ ¬ v 89 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b62 : ¬ v 62 := u5x0 (d1594 v h) (neg2 b45) (neg2 b89) (neg2 b46) (neg2 b92)
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b22 : ¬ v 22 := u4x0 h.g2.c422 (neg2 b24) (neg2 b43) (neg2 b45)
  have b31 : v 31 := u7x1 (d3031 v h) b35 (neg2 b44) b47 (neg2 b89) b5 b63
  have b26 : v 26 := u4x1 h.g4.c850 b22 b60 b62
  exact u4x4 h.g1.c391 (neg2 b24) (neg2 b26) (neg2 b31) (neg2 b33)

theorem d3696 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 48 ∨ v 63 ∨ v 47 ∨ v 66 ∨ v 6 ∨ ¬ v 89 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  have b8 : ¬ v 8 := u9x1 (d3287 v h) b47 (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  exact u10x10 (d3241 v h) (neg2 b89) b47 (neg2 b92) b8 (neg2 b33) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)

theorem d3697 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 49 ∨ v 63 ∨ v 47 ∨ v 66 ∨ ¬ v 89 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b75 : v 75 := u5x1 (d3320 v h) b46 (neg2 b92) b49 b66
  have b67 : v 67 := u4x2 h.g6.c1230 b46 b47 b49
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  have b31 : v 31 := u5x0 (d1998 v h) (neg2 b89) b35 b69 b63
  exact u4x4 h.g1.c391 (neg2 b24) (neg2 b26) (neg2 b31) (neg2 b33)

theorem d3698 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 47 ∨ v 66 ∨ v 6 ∨ ¬ v 89 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b49 : ¬ v 49 := u9x0 (d3694 v h) b63 (neg2 b92) b47 b66 b6 (neg2 b89) b35 (neg2 b33)
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b48 : v 48 := u10x0 (d3695 v h) b49 b63 b47 b66 b61 (neg2 b89) b35 (neg2 b33) (neg2 b92)
  have b62 : ¬ v 62 := u9x0 (d3696 v h) (neg2 b48) b63 b47 b66 b6 (neg2 b89) (neg2 b33) (neg2 b92)
  have b46 : v 46 := u9x0 (d3697 v h) b49 b63 b47 b66 (neg2 b89) b35 (neg2 b33) (neg2 b92)
  have b15 : ¬ v 15 := u4x0 h.g1.c339 (neg2 b18) (neg2 b43) (neg2 b46)
  have b19 : v 19 := u4x1 h.g4.c769 b15 b60 b62
  have b32 : ¬ v 32 := u4x2 h.g1.c310 (neg2 b18) (neg2 b19) (neg2 b33)
  have b69 : v 69 := u5x2 (d3041 v h) b32 b35 b66 (neg2 b92)
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  exact u4x4 h.g2.c488 (neg2 b29) (neg2 b34) (neg2 b43) (neg2 b48)

theorem d3699 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 66 ∨ v 6 ∨ ¬ v 89 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b63 : v 63 := u8x0 (d3698 v h) b47 b66 b6 (neg2 b89) b35 (neg2 b33) (neg2 b92)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b32 : v 32 := u4x0 (d2932 v h) b35 (neg2 b92) (neg2 b63)
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b7 : ¬ v 7 := u3x0 (d1767 v h) (neg2 b16) (neg2 b18)
  have b30 : ¬ v 30 := u4x2 h.g1.c302 (neg2 b16) (neg2 b18) (neg2 b32)
  have b62 : ¬ v 62 := u3x1 h.g8.c1438 (neg2 b92) b7
  have b48 : v 48 := u8x7 (d3077 v h) (neg2 b33) b30 (neg2 b18) (neg2 b63) (neg2 b92) b62 b8
  have b43 : v 43 := u4x0 h.g6.c1147 b47 b60 b62
  have b49 : ¬ v 49 := u4x1 (d3247 v h) (neg2 b43) b8 (neg2 b48)
  have b46 : ¬ v 46 := u4x3 h.g1.c339 (neg2 b15) (neg2 b18) (neg2 b43)
  exact u5x5 (d3320 v h) b46 b75 (neg2 b92) b49 b66

theorem d3700 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 48 ∨ v 63 ∨ ¬ v 47 ∨ v 66 ∨ v 61 ∨ ¬ v 89 ∨ v 35 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  exact u10x10 (d3085 v h) (neg2 b89) b35 (neg2 b47) b66 b61 (neg2 b7) (neg2 b5) (neg2 b92) b63 b48

theorem d3701 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 8 ∨ v 48 ∨ v 63 ∨ ¬ v 47 ∨ v 66 ∨ v 61 ∨ ¬ v 89 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b62 : ¬ v 62 := u9x0 (d3700 v h) b48 b63 (neg2 b47) b66 b61 (neg2 b89) b35 (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b7 : ¬ v 7 := u10x5 (d3085 v h) (neg2 b89) b35 (neg2 b47) b66 b61 (neg2 b5) (neg2 b92) b63 b48
  have b13 : ¬ v 13 := u11x6 (d3047 v h) (neg2 b33) (neg2 b89) (neg2 b65) b63 (neg2 b92) (neg2 b68) b7 b62 b8 b48
  have b67 : v 67 := u3x1 (d1848 v h) b13 b7
  have b31 : ¬ v 31 := u6x1 (d3210 v h) (neg2 b24) (neg2 b33) (neg2 b67) b61 (neg2 b5)
  have b69 : v 69 := u5x3 (d1998 v h) b31 (neg2 b89) b35 b63
  have b75 : v 75 := u11x5 (d3019 v h) b31 (neg2 b89) (neg2 b65) b35 (neg2 b47) (neg2 b5) b63 b61 b7 b48
  exact u2x2 (d2864 v h) (neg2 b69) (neg2 b75)

theorem d3702 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 5 ∨ v 8 ∨ v 62 ∨ v 48 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 47 ∨ v 66 ∨ ¬ v 89 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b69 : v 69 := u5x3 (d1998 v h) b31 (neg2 b89) b35 b63
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b13 : ¬ v 13 := u13x9 (d3036 v h) (neg2 b49) b31 b66 (neg2 b47) (neg2 b33) (neg2 b89) (neg2 b65) b63 (neg2 b92) b62 b8 b48
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b11 : v 11 := u3x1 (d1845 v h) b5 b13
  exact u3x3 (d1781 v h) (neg2 b11) (neg2 b30) (neg2 b34)

theorem d3703 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 15 ∨ v 19 ∨ ¬ v 22 ∨ v 26 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 65 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b64 : v 64 := u3x2 (d1839 v h) b13 b5
  have b16 : v 16 := u4x0 h.g4.c800 b19 (neg2 b64) (neg2 b65)
  have b7 : ¬ v 7 := u3x0 (d1767 v h) (neg2 b16) (neg2 b18)
  have b23 : ¬ v 23 := u4x3 h.g1.c274 (neg2 b15) (neg2 b16) (neg2 b22)
  have b67 : v 67 := u3x1 (d1848 v h) b13 b7
  exact u4x4 h.g4.c881 b23 b26 (neg2 b67) (neg2 b68)

theorem d3704 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 48 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 47 ∨ v 66 ∨ v 61 ∨ ¬ v 89 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b62 : ¬ v 62 := u9x0 (d3700 v h) b48 b63 (neg2 b47) b66 b61 (neg2 b89) b35 (neg2 b92)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b5 : ¬ v 5 := u11x0 (d3701 v h) b8 b48 b63 (neg2 b47) b66 b61 (neg2 b89) b35 (neg2 b33) (neg2 b92)
  have b31 : v 31 := u13x0 (d3702 v h) b5 b8 b62 b48 (neg2 b49) b63 (neg2 b47) b66 (neg2 b89) b35 (neg2 b33) (neg2 b92)
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b22 : v 22 := u4x0 h.g4.c850 b26 b60 b62
  have b32 : v 32 := u5x0 (d3041 v h) b35 b69 b66 (neg2 b92)
  have b19 : ¬ v 19 := u4x1 h.g1.c310 (neg2 b18) (neg2 b32) (neg2 b33)
  have b15 : v 15 := u4x0 h.g4.c769 b19 b60 b62
  have b13 : v 13 := u9x0 (d3703 v h) (neg2 b15) b19 (neg2 b22) b26 b5 (neg2 b18) (neg2 b65) (neg2 b68)
  have b7 : ¬ v 7 := u9x5 (d3002 v h) (neg2 b92) (neg2 b89) (neg2 b65) (neg2 b13) b63 b62 b8 b48
  exact u11x11 (d3047 v h) (neg2 b33) (neg2 b89) (neg2 b65) b63 (neg2 b92) (neg2 b68) (neg2 b13) b7 b62 b8 b48

theorem d3705 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 49 ∨ v 63 ∨ v 66 ∨ v 6 ∨ ¬ v 89 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b47 : v 47 := u7x0 (d3699 v h) b66 b6 (neg2 b89) b35 (neg2 b33) (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b62 : ¬ v 62 := u9x0 (d3700 v h) b48 b63 (neg2 b47) b66 b61 (neg2 b89) b35 (neg2 b92)
  have b8 : v 8 := u11x0 (d3704 v h) b48 (neg2 b49) b63 (neg2 b47) b66 b61 (neg2 b89) b35 (neg2 b33) (neg2 b92)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b19 : v 19 := u4x1 h.g4.c769 b15 b60 b62
  have b32 : ¬ v 32 := u4x2 h.g1.c310 (neg2 b18) (neg2 b19) (neg2 b33)
  have b12 : ¬ v 12 := u5x2 (d3082 v h) b35 b32 b66 (neg2 b92)
  have b14 : ¬ v 14 := u12x1 (d3103 v h) b32 b35 (neg2 b47) (neg2 b49) (neg2 b89) (neg2 b65) b66 b62 (neg2 b92) b63 (neg2 b8)
  exact u4x4 h.g4.c705 b6 b63 b12 b14

theorem d3706 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 34 ∨ v 63 ∨ v 66 ∨ ¬ v 89 ∨ v 35 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  exact u6x6 (d3243 v h) b35 b34 b66 (neg2 b5) b63 (neg2 b7)

theorem d3707 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 62 ∨ ¬ v 31 ∨ ¬ v 48 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 47 ∨ v 66 ∨ v 61 ∨ ¬ v 89 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b32 : v 32 := u6x2 (d3424 v h) (neg2 b47) (neg2 b49) (neg2 b33) b66 (neg2 b48)
  have b19 : ¬ v 19 := u4x1 h.g1.c310 (neg2 b18) (neg2 b32) (neg2 b33)
  have b15 : v 15 := u4x0 h.g4.c770 b19 b60 (neg2 b65)
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b7 : ¬ v 7 := u8x6 (d3357 v h) (neg2 b47) (neg2 b33) (neg2 b49) b66 (neg2 b5) b63 (neg2 b48)
  have b67 : ¬ v 67 := u6x3 (d3210 v h) (neg2 b24) (neg2 b31) (neg2 b33) b61 (neg2 b5)
  have b14 : v 14 := u3x1 (d1866 v h) b67 b8
  have b13 : v 13 := u3x0 (d1848 v h) b67 b7
  exact u12x12 (d3588 v h) (neg2 b14) b61 (neg2 b13) b66 (neg2 b89) b62 (neg2 b92) (neg2 b32) (neg2 b49) (neg2 b47) (neg2 b31) b63

theorem d3708 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 63 ∨ v 66 ∨ v 6 ∨ ¬ v 89 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b47 : v 47 := u7x0 (d3699 v h) b66 b6 (neg2 b89) b35 (neg2 b33) (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b48 : v 48 := u9x0 (d3705 v h) (neg2 b49) b63 b66 b6 (neg2 b89) b35 (neg2 b33) (neg2 b92)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b32 : v 32 := u6x2 (d3424 v h) (neg2 b47) (neg2 b49) (neg2 b33) b66 (neg2 b48)
  have b31 : v 31 := u4x0 h.g5.c975 b63 b34 b35
  have b19 : ¬ v 19 := u4x1 h.g1.c310 (neg2 b18) (neg2 b32) (neg2 b33)
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b15 : v 15 := u4x0 h.g4.c770 b19 b60 (neg2 b65)
  have b22 : v 22 := u4x0 h.g4.c851 b26 b60 (neg2 b68)
  have b62 : ¬ v 62 := u7x0 (d3706 v h) b34 b63 b66 (neg2 b89) b35 (neg2 b92)
  have b5 : ¬ v 5 := u12x0 (d3707 v h) b62 (neg2 b31) (neg2 b48) (neg2 b49) b63 (neg2 b47) b66 b61 (neg2 b89) (neg2 b33) (neg2 b92)
  have b13 : v 13 := u9x0 (d3703 v h) (neg2 b15) b19 (neg2 b22) b26 b5 (neg2 b18) (neg2 b65) (neg2 b68)
  have b14 : ¬ v 14 := u12x0 (d3588 v h) b61 (neg2 b13) b66 (neg2 b89) b62 (neg2 b92) (neg2 b32) (neg2 b49) (neg2 b47) (neg2 b31) b63
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  have b16 : v 16 := u4x0 h.g4.c797 b19 b59 (neg2 b65)
  have b23 : v 23 := u4x0 h.g4.c878 b26 b59 (neg2 b68)
  exact u4x4 h.g1.c274 (neg2 b15) (neg2 b16) (neg2 b22) (neg2 b23)

theorem d3709 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 49 ∨ v 63 ∨ ¬ v 47 ∨ v 66 ∨ ¬ v 18 ∨ ¬ v 89 ∨ v 35 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b19 : ¬ v 19 := u4x1 h.g1.c352 (neg2 b18) (neg2 b46) (neg2 b47)
  exact u6x6 (d3037 v h) b35 b19 b31 (neg2 b89) (neg2 b65) b63

theorem d3710 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 66 ∨ v 6 ∨ ¬ v 89 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b47 : v 47 := u7x0 (d3699 v h) b66 b6 (neg2 b89) b35 (neg2 b33) (neg2 b92)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b49 : ¬ v 49 := u8x0 (d3708 v h) b63 b66 b6 (neg2 b89) b35 (neg2 b33) (neg2 b92)
  have b48 : v 48 := u9x0 (d3709 v h) b49 b63 (neg2 b47) b66 (neg2 b18) (neg2 b89) b35 (neg2 b33)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b32 : v 32 := u4x0 h.g5.c1002 b66 b34 b35
  have b31 : v 31 := u4x0 h.g5.c975 b63 b34 b35
  have b62 : ¬ v 62 := u7x0 (d3706 v h) b34 b63 b66 (neg2 b89) b35 (neg2 b92)
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b22 : v 22 := u4x0 h.g4.c850 b26 b60 b62
  have b75 : v 75 := u5x1 (d3320 v h) b46 (neg2 b92) b49 b66
  exact u5x5 (d2568 v h) (neg2 b22) b26 (neg2 b68) (neg2 b48) (neg2 b75)

theorem d3711 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 6 ∨ ¬ v 89 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b47 : v 47 := u7x0 (d3699 v h) b66 b6 (neg2 b89) b35 (neg2 b33) (neg2 b92)
  have b63 : v 63 := u7x0 (d3710 v h) b66 b6 (neg2 b89) b35 (neg2 b33) (neg2 b92)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b32 : v 32 := u4x0 (d2932 v h) b35 (neg2 b92) (neg2 b63)
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b7 : ¬ v 7 := u3x0 (d1767 v h) (neg2 b16) (neg2 b18)
  have b30 : ¬ v 30 := u4x2 h.g1.c302 (neg2 b16) (neg2 b18) (neg2 b32)
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  have b62 : ¬ v 62 := u3x1 h.g8.c1438 (neg2 b92) b7
  have b49 : ¬ v 49 := u9x0 (d3076 v h) (neg2 b33) b30 (neg2 b18) (neg2 b47) (neg2 b63) (neg2 b92) b62 b8
  exact u5x5 (d3320 v h) b46 b75 (neg2 b92) b49 b66

theorem d3712 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 66 ∨ v 6 ∨ ¬ v 24 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b5 : ¬ v 5 := u3x1 (d1772 v h) (neg2 b23) (neg2 b24)
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b63 : ¬ v 63 := u2x0 (d1929 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b43 : v 43 := u4x0 h.g6.c1147 b47 b60 b62
  have b48 : v 48 := u5x4 (d3108 v h) b47 (neg2 b66) b61 b62
  have b45 : ¬ v 45 := u4x3 h.g2.c422 (neg2 b22) (neg2 b24) (neg2 b43)
  have b49 : ¬ v 49 := u4x1 (d3267 v h) (neg2 b43) b6 (neg2 b48)
  exact u5x5 (d2007 v h) b45 b75 b49 (neg2 b89) b63

theorem d3713 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 89 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b66 : v 66 := u6x0 (d3711 v h) b6 (neg2 b89) b35 (neg2 b33) (neg2 b92)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b63 : ¬ v 63 := u2x0 (d1929 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b5 : ¬ v 5 := u3x1 (d1772 v h) (neg2 b23) (neg2 b24)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b31 : v 31 := u5x0 (d1998 v h) (neg2 b89) b35 b69 b63
  have b47 : v 47 := u5x0 (d3712 v h) (neg2 b66) b6 (neg2 b24) (neg2 b89)
  have b45 : ¬ v 45 := u4x2 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b47)
  have b49 : v 49 := u5x2 (d2007 v h) b45 b75 (neg2 b89) b63
  have b54 : ¬ v 54 := u8x0 (d2974 v h) b78 (neg2 b31) (neg2 b33) (neg2 b49) (neg2 b47) (neg2 b89) b63
  have b50 : v 50 := u4x0 h.g6.c1255 b54 b60 b62
  have b59 : v 59 := u6x2 (d3187 v h) b54 (neg2 b24) b61 (neg2 b89) (neg2 b66)
  have b52 : ¬ v 52 := u4x3 h.g2.c443 (neg2 b22) (neg2 b24) (neg2 b50)
  have b14 : v 14 := u4x3 h.g3.c702 b6 b63 (neg2 b59)
  exact u8x8 (d2975 v h) b52 b78 (neg2 b14) (neg2 b49) (neg2 b47) (neg2 b89) b63 b62

theorem d3714 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 49 ∨ v 63 ∨ v 47 ∨ ¬ v 89 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b6 : v 6 := u5x0 (d3713 v h) (neg2 b89) b35 (neg2 b33) (neg2 b92)
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  have b26 : v 26 := u4x1 h.g4.c851 b22 b60 (neg2 b68)
  have b31 : ¬ v 31 := u4x2 h.g1.c391 (neg2 b24) (neg2 b26) (neg2 b33)
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b69 : v 69 := u5x3 (d1998 v h) b31 (neg2 b89) b35 b63
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b11 : ¬ v 11 := u3x0 (d1781 v h) (neg2 b30) (neg2 b34)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b19 : v 19 := u6x1 (d3037 v h) b35 b31 (neg2 b89) (neg2 b65) b63
  have b32 : ¬ v 32 := u4x2 h.g1.c310 (neg2 b18) (neg2 b19) (neg2 b33)
  have b66 : ¬ v 66 := u2x0 (d1874 v h) b22
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  have b8 : ¬ v 8 := u4x2 (d1740 v h) (neg2 b62) b11 (neg2 b6)
  exact u12x12 (d3238 v h) b35 (neg2 b49) b32 (neg2 b89) b47 (neg2 b92) b8 (neg2 b33) b66 (neg2 b5) b63 (neg2 b7)

theorem d3715 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 63 ∨ v 47 ∨ ¬ v 89 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b6 : v 6 := u5x0 (d3713 v h) (neg2 b89) b35 (neg2 b33) (neg2 b92)
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  have b26 : v 26 := u4x1 h.g4.c851 b22 b60 (neg2 b68)
  have b31 : ¬ v 31 := u4x2 h.g1.c391 (neg2 b24) (neg2 b26) (neg2 b33)
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b69 : v 69 := u5x3 (d1998 v h) b31 (neg2 b89) b35 b63
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b11 : ¬ v 11 := u3x0 (d1781 v h) (neg2 b30) (neg2 b34)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b12 : ¬ v 12 := u3x1 (d1817 v h) (neg2 b34) (neg2 b29)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b75 : ¬ v 75 := u2x1 (d2864 v h) (neg2 b69)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b19 : v 19 := u6x1 (d3037 v h) b35 b31 (neg2 b89) (neg2 b65) b63
  have b64 : v 64 := u4x2 h.g5.c969 b31 b63 b35
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b66 : ¬ v 66 := u2x0 (d1874 v h) b22
  have b62 : ¬ v 62 := u8x0 (d3714 v h) (neg2 b49) b63 b47 (neg2 b89) b35 (neg2 b33) (neg2 b92)
  have b43 : v 43 := u4x0 h.g6.c1147 b47 b60 b62
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  have b48 : ¬ v 48 := u4x3 h.g2.c488 (neg2 b29) (neg2 b34) (neg2 b43)
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b8 : v 8 := u3x2 (d1872 v h) b14 b12
  have b7 : v 7 := u11x0 (d3133 v h) (neg2 b6) b48 (neg2 b89) (neg2 b65) b66 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8)
  have b74 : ¬ v 74 := u5x0 (d1946 v h) (neg2 b92) (neg2 b89) (neg2 b8) (neg2 b6)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b42 : v 42 := u8x0 (d3122 v h) (neg2 b73) b72 (neg2 b6) b66 (neg2 b92) b63 (neg2 b8)
  exact u18x18 (d3121 v h) (neg2 b42) (neg2 b54) (neg2 b73) (neg2 b19) (neg2 b64) b11 b12 (neg2 b34) (neg2 b43) b47 b75 (neg2 b49) (neg2 b7) (neg2 b65) b66 (neg2 b33) (neg2 b92) b87

theorem d3716 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 47 ∨ ¬ v 89 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b6 : v 6 := u5x0 (d3713 v h) (neg2 b89) b35 (neg2 b33) (neg2 b92)
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  have b26 : v 26 := u4x1 h.g4.c851 b22 b60 (neg2 b68)
  have b31 : ¬ v 31 := u4x2 h.g1.c391 (neg2 b24) (neg2 b26) (neg2 b33)
  have b69 : v 69 := u5x3 (d1998 v h) b31 (neg2 b89) b35 b63
  have b75 : ¬ v 75 := u2x1 (d2864 v h) (neg2 b69)
  have b49 : ¬ v 49 := u7x0 (d3715 v h) b63 b47 (neg2 b89) b35 (neg2 b33) (neg2 b92)
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  exact u3x3 (d1826 v h) (neg2 b45) (neg2 b43) (neg2 b6)

theorem d3717 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 89 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b6 : v 6 := u5x0 (d3713 v h) (neg2 b89) b35 (neg2 b33) (neg2 b92)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b77 : ¬ v 77 := u5x0 (d1711 v h) b47 b60 (neg2 b89) (neg2 b6)
  have b63 : v 63 := u6x0 (d3716 v h) b47 (neg2 b89) b35 (neg2 b33) (neg2 b92)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b7 : ¬ v 7 := u3x0 (d1767 v h) (neg2 b16) (neg2 b18)
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b62 : ¬ v 62 := u3x1 h.g8.c1438 (neg2 b92) b7
  have b44 : v 44 := u4x0 h.g6.c1177 b47 (neg2 b76) b61
  have b43 : v 43 := u4x0 h.g6.c1147 b47 b60 b62
  exact u4x4 h.g1.c337 (neg2 b15) (neg2 b16) (neg2 b43) (neg2 b44)

theorem d3718 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 89 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b6 : v 6 := u5x0 (d3713 v h) (neg2 b89) b35 (neg2 b33) (neg2 b92)
  have b47 : v 47 := u5x0 (d3717 v h) (neg2 b89) b35 (neg2 b33) (neg2 b92)
  have b45 : ¬ v 45 := u6x2 (d1551 v h) (neg2 b24) (neg2 b47) (neg2 b6) b60 (neg2 b68)
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  have b26 : v 26 := u4x1 h.g4.c851 b22 b60 (neg2 b68)
  have b31 : ¬ v 31 := u4x2 h.g1.c391 (neg2 b24) (neg2 b26) (neg2 b33)
  have b69 : v 69 := u5x3 (d1998 v h) b31 (neg2 b89) b35 b63
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b75 : ¬ v 75 := u2x1 (d2864 v h) (neg2 b69)
  have b48 : ¬ v 48 := u4x3 h.g2.c502 (neg2 b33) (neg2 b34) (neg2 b47)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b11 : ¬ v 11 := u3x0 (d1781 v h) (neg2 b30) (neg2 b34)
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b49 : v 49 := u5x2 (d2007 v h) b45 b75 (neg2 b89) b63
  have b62 : v 62 := u8x5 (d1577 v h) b63 (neg2 b26) (neg2 b24) (neg2 b47) b50 b60 (neg2 b76)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  have b8 : ¬ v 8 := u4x2 (d1740 v h) (neg2 b62) b11 (neg2 b6)
  exact u8x8 (d2958 v h) (neg2 b89) (neg2 b49) b48 b63 (neg2 b47) (neg2 b7) (neg2 b5) b8

theorem d3719 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b6 : v 6 := u5x0 (d3713 v h) (neg2 b89) b35 (neg2 b33) (neg2 b92)
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  have b66 : ¬ v 66 := u2x0 (d1874 v h) b22
  have b47 : v 47 := u5x0 (d3717 v h) (neg2 b89) b35 (neg2 b33) (neg2 b92)
  have b63 : v 63 := u5x0 (d3718 v h) (neg2 b89) b35 (neg2 b33) (neg2 b92)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b32 : v 32 := u4x0 (d2932 v h) b35 (neg2 b92) (neg2 b63)
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b7 : ¬ v 7 := u3x0 (d1767 v h) (neg2 b16) (neg2 b18)
  have b30 : ¬ v 30 := u4x2 h.g1.c302 (neg2 b16) (neg2 b18) (neg2 b32)
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  have b62 : ¬ v 62 := u3x1 h.g8.c1438 (neg2 b92) b7
  have b49 : ¬ v 49 := u9x0 (d3076 v h) (neg2 b33) b30 (neg2 b18) (neg2 b47) (neg2 b63) (neg2 b92) b62 b8
  exact u5x5 (d3320 v h) b46 b75 (neg2 b92) b49 b66

theorem d3720 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 8 ∨ v 48 ∨ ¬ v 7 ∨ v 66 ∨ ¬ v 88 ∨ v 63 ∨ v 47 ∨ v 35 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  have b69 : v 69 := u5x2 (d3041 v h) b32 b35 b66 (neg2 b92)
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b5 : ¬ v 5 := u9x6 (d2905 v h) (neg2 b69) (neg2 b88) b66 (neg2 b92) b63 (neg2 b7) b8 b48
  exact u6x6 (d2312 v h) (neg2 b30) (neg2 b29) (neg2 b34) b47 (neg2 b44) b5

theorem d3721 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 32 ∨ v 61 ∨ ¬ v 7 ∨ ¬ v 64 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b19 : ¬ v 19 := u4x1 h.g1.c310 (neg2 b18) (neg2 b32) (neg2 b33)
  exact u4x4 h.g4.c799 b16 b19 (neg2 b64) b61

theorem d3722 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 48 ∨ ¬ v 62 ∨ v 66 ∨ ¬ v 49 ∨ v 59 ∨ v 63 ∨ v 47 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  have b32 : v 32 := u10x0 (d3720 v h) b8 b48 (neg2 b7) b66 (neg2 b88) b63 b47 b35 (neg2 b92)
  have b39 : ¬ v 39 := u6x0 (d2922 v h) (neg2 b33) b61 (neg2 b32) b59 (neg2 b7)
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b18 : ¬ v 18 := u6x0 (d3721 v h) (neg2 b32) b61 (neg2 b7) (neg2 b64) (neg2 b33)
  have b5 : ¬ v 5 := u7x4 (d2890 v h) (neg2 b92) b18 b47 (neg2 b7) b8 b48
  have b21 : v 21 := u4x3 h.g4.c810 b18 b66 (neg2 b64)
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  have b16 : ¬ v 16 := u4x0 h.g1.c347 (neg2 b21) (neg2 b44) (neg2 b49)
  have b42 : v 42 := u5x1 (d1555 v h) b39 b66 b74 (neg2 b11)
  have b19 : v 19 := u4x1 h.g4.c799 b16 (neg2 b64) b61
  have b37 : ¬ v 37 := u4x0 h.g3.c536 (neg2 b42) (neg2 b44) (neg2 b49)
  have b40 : ¬ v 40 := u4x2 h.g1.c335 (neg2 b19) (neg2 b21) (neg2 b42)
  exact u4x4 h.g5.c1066 b37 b40 b59 b61

theorem d3723 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 18 ∨ ¬ v 8 ∨ v 48 ∨ ¬ v 62 ∨ v 66 ∨ v 63 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b5 : ¬ v 5 := u8x2 (d3088 v h) b61 (neg2 b7) (neg2 b33) (neg2 b92) b63 (neg2 b8) b48
  have b32 : ¬ v 32 := u6x1 (d3721 v h) (neg2 b18) b61 (neg2 b7) (neg2 b64) (neg2 b33)
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  have b69 : v 69 := u5x2 (d3041 v h) b32 b35 b66 (neg2 b92)
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  have b30 : ¬ v 30 := u3x1 (d1781 v h) (neg2 b11) (neg2 b34)
  exact u2x2 (d1881 v h) (neg2 b69) b30

theorem d3724 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 8 ∨ v 48 ∨ ¬ v 62 ∨ v 66 ∨ v 6 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b5 : ¬ v 5 := u8x1 (d3111 v h) (neg2 b7) b66 (neg2 b61) (neg2 b92) b63 (neg2 b8) b48
  have b12 : v 12 := u3x1 (d1862 v h) (neg2 b61) b6
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  exact u4x4 h.g0.c17 (neg2 b7) (neg2 b11) (neg2 b8) (neg2 b12)

theorem d3725 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 62 ∨ v 66 ∨ ¬ v 49 ∨ v 6 ∨ v 63 ∨ v 47 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b8 : v 8 := u11x0 (d3722 v h) b48 (neg2 b62) b66 (neg2 b49) b59 b63 b47 b35 (neg2 b33) (neg2 b92)
  have b61 : ¬ v 61 := u8x0 (d3724 v h) (neg2 b8) b48 (neg2 b62) b66 b6 b63 (neg2 b92)
  have b5 : ¬ v 5 := u8x2 (d3088 v h) b61 (neg2 b7) (neg2 b33) (neg2 b92) b63 (neg2 b8) b48
  have b18 : ¬ v 18 := u10x1 (d3723 v h) b61 (neg2 b8) b48 (neg2 b62) b66 b63 b35 (neg2 b33) (neg2 b92)
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b12 : ¬ v 12 := u4x3 h.g0.c17 (neg2 b7) (neg2 b11) (neg2 b8)
  exact u3x3 (d1861 v h) b12 b65 b6

theorem d3726 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 48 ∨ ¬ v 62 ∨ v 66 ∨ v 59 ∨ v 6 ∨ v 63 ∨ v 47 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b5 : ¬ v 5 := u9x5 (d3246 v h) (neg2 b92) b8 (neg2 b33) b66 b6 b63 (neg2 b7) (neg2 b48)
  have b44 : v 44 := u4x0 h.g6.c1174 b47 b59 b61
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  exact u3x3 (d1793 v h) (neg2 b44) (neg2 b11) (neg2 b48)

theorem d3727 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 66 ∨ ¬ v 49 ∨ v 6 ∨ v 63 ∨ v 47 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b48 : v 48 := u10x0 (d3725 v h) (neg2 b62) b66 (neg2 b49) b6 b63 b47 b35 (neg2 b33) (neg2 b92)
  have b43 : ¬ v 43 := u4x0 (d3267 v h) (neg2 b49) b6 (neg2 b48)
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  have b8 : v 8 := u10x0 (d3726 v h) (neg2 b48) (neg2 b62) b66 b59 b6 b63 b47 (neg2 b33) (neg2 b92)
  have b5 : ¬ v 5 := u9x5 (d3287 v h) b47 (neg2 b8) (neg2 b33) b66 b6 b63 (neg2 b7) (neg2 b48)
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  have b12 : ¬ v 12 := u4x3 h.g0.c17 (neg2 b7) (neg2 b11) (neg2 b8)
  have b44 : ¬ v 44 := u3x0 (d1793 v h) (neg2 b11) (neg2 b48)
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  exact u4x4 h.g6.c1177 b44 b47 (neg2 b76) b61

theorem d3730 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 61 ∨ v 48 ∨ v 62 ∨ ¬ v 64 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b15 : v 15 := u4x0 h.g4.c772 b19 (neg2 b64) b62
  have b16 : v 16 := u4x0 h.g4.c799 b19 (neg2 b64) b61
  exact u6x6 (d3057 v h) b47 (neg2 b16) (neg2 b15) b61 b62 b48

theorem d3731 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 32 ∨ v 48 ∨ v 62 ∨ v 66 ∨ ¬ v 49 ∨ v 59 ∨ v 63 ∨ v 47 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b43 : v 43 := u4x0 h.g6.c1147 b47 b60 b62
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b67 : v 67 := u3x0 (d1866 v h) b14 b8
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b72 : ¬ v 72 := u3x0 (d3032 v h) (neg2 b44) (neg2 b43)
  have b19 : v 19 := u6x0 (d3730 v h) b61 b48 b62 (neg2 b64) b47
  have b18 : ¬ v 18 := u4x0 h.g1.c310 (neg2 b19) (neg2 b32) (neg2 b33)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b21 : v 21 := u4x3 h.g4.c810 b18 b66 (neg2 b64)
  have b45 : v 45 := u4x0 h.g6.c1189 b63 b48 b65
  have b42 : ¬ v 42 := u7x0 (d2442 v h) b60 (neg2 b19) b62 (neg2 b43) (neg2 b21) (neg2 b49)
  have b22 : ¬ v 22 := u4x0 h.g2.c422 (neg2 b24) (neg2 b43) (neg2 b45)
  have b31 : ¬ v 31 := u6x5 (d2123 v h) (neg2 b33) (neg2 b24) b59 (neg2 b45) b61
  have b39 : v 39 := u5x0 (d2396 v h) b42 b66 b72 (neg2 b92)
  have b26 : v 26 := u4x1 h.g4.c851 b22 b60 (neg2 b68)
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b40 : ¬ v 40 := u4x3 h.g2.c478 (neg2 b32) (neg2 b33) (neg2 b39)
  have b41 : ¬ v 41 := u4x3 h.g2.c479 (neg2 b32) (neg2 b34) (neg2 b39)
  have b38 : ¬ v 38 := u7x0 (d2482 v h) (neg2 b26) b59 (neg2 b24) b61 (neg2 b45) (neg2 b44)
  exact u4x4 h.g6.c1099 b38 b40 b41 b65

theorem d3732 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 49 ∨ v 6 ∨ v 63 ∨ v 47 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b62 : ¬ v 62 := u9x0 (d3727 v h) b66 (neg2 b49) b6 b63 b47 b35 (neg2 b33) (neg2 b92)
  have b43 : v 43 := u4x0 h.g6.c1147 b47 b60 b62
  have b48 : ¬ v 48 := u4x3 (d3267 v h) (neg2 b43) (neg2 b49) b6
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b32 : v 32 := u5x1 (d3082 v h) b35 (neg2 b12) b66 (neg2 b92)
  have b8 : v 8 := u12x0 (d3731 v h) (neg2 b32) b48 b62 b66 (neg2 b49) b59 b63 b47 b35 (neg2 b33) (neg2 b92)
  have b18 : ¬ v 18 := u6x0 (d3136 v h) (neg2 b32) (neg2 b64) b62 (neg2 b33) (neg2 b8)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b45 : v 45 := u4x0 h.g6.c1189 b63 b48 b65
  have b53 : ¬ v 53 := u6x2 (d2456 v h) b65 b66 (neg2 b8) b62 b63
  have b78 : v 78 := u7x1 (d2417 v h) b53 b66 (neg2 b88) (neg2 b49) (neg2 b45) (neg2 b92)
  have b50 : v 50 := u2x1 (d1878 v h) (neg2 b78)
  have b52 : ¬ v 52 := u4x3 h.g3.c569 (neg2 b43) (neg2 b45) (neg2 b50)
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  exact u4x4 h.g7.c1297 b52 b63 b55 b65

theorem d3733 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 48 ∨ ¬ v 45 ∨ ¬ v 62 ∨ ¬ v 66 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 88 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  have b24 : ¬ v 24 := u6x1 (d1995 v h) b47 b59 b61 (neg2 b88) (neg2 b66)
  exact u6x6 (d2025 v h) (neg2 b44) (neg2 b49) (neg2 b62) (neg2 b45) b24 (neg2 b66)

theorem d3734 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 62 ∨ ¬ v 66 ∨ v 6 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b8 : v 8 := u3x2 h.g8.c1439 (neg2 b92) (neg2 b61)
  have b12 : v 12 := u3x1 (d1862 v h) (neg2 b61) b6
  have b11 : ¬ v 11 := u4x1 h.g0.c17 (neg2 b7) (neg2 b8) (neg2 b12)
  have b27 : ¬ v 27 := u3x0 (d1811 v h) (neg2 b22) (neg2 b12)
  have b5 : v 5 := u3x1 (d1844 v h) (neg2 b62) b11
  have b24 : v 24 := u4x0 h.g5.c902 (neg2 b66) b27 (neg2 b68)
  exact u3x3 (d1772 v h) (neg2 b23) (neg2 b5) (neg2 b24)

theorem d3735 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 66 ∨ ¬ v 49 ∨ v 6 ∨ v 63 ∨ v 47 ∨ v 89 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b45 : v 45 := u9x0 (d3269 v h) (neg2 b92) b89 b59 b47 b75 b6 b87 (neg2 b7)
  have b61 : ¬ v 61 := u5x0 (d3734 v h) (neg2 b62) (neg2 b66) b6 (neg2 b92)
  have b44 : v 44 := u4x0 h.g6.c1174 b47 b59 b61
  have b24 : ¬ v 24 := u6x1 (d1995 v h) b47 b59 b61 (neg2 b88) (neg2 b66)
  have b48 : v 48 := u9x1 (d3733 v h) b61 (neg2 b45) (neg2 b62) (neg2 b66) (neg2 b49) b59 (neg2 b88) b47
  exact u6x6 (d3338 v h) (neg2 b44) (neg2 b49) b24 (neg2 b23) b63 (neg2 b48)

theorem d3736 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 6 ∨ v 63 ∨ v 47 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b66 : v 66 := u8x0 (d3732 v h) (neg2 b49) b6 b63 b47 b35 (neg2 b33) (neg2 b92)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b62 : ¬ v 62 := u8x0 (d3735 v h) (neg2 b66) (neg2 b49) b6 b63 b47 b89 (neg2 b92)
  have b43 : v 43 := u4x0 h.g6.c1147 b47 b60 b62
  have b44 : ¬ v 44 := u3x2 (d2318 v h) (neg2 b66) (neg2 b43)
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b45 : v 45 := u6x1 (d1517 v h) b59 b6 b47 b87 b44
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b24 : ¬ v 24 := u4x1 h.g2.c422 (neg2 b22) (neg2 b43) (neg2 b45)
  have b27 : ¬ v 27 := u3x0 (d1811 v h) (neg2 b22) (neg2 b12)
  exact u4x4 h.g4.c893 b24 b63 b27 (neg2 b68)

theorem d3737 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 49 ∨ v 59 ∨ v 6 ∨ v 63 ∨ v 47 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b46 : ¬ v 46 := u3x2 (d1791 v h) (neg2 b44) (neg2 b7)
  have b48 : v 48 := u4x2 h.g6.c1218 b46 b66 b49
  have b8 : v 8 := u10x0 (d3726 v h) (neg2 b48) (neg2 b62) b66 b59 b6 b63 b47 (neg2 b33) (neg2 b92)
  have b11 : ¬ v 11 := u3x1 (d1793 v h) (neg2 b44) (neg2 b48)
  have b5 : ¬ v 5 := u9x5 (d3287 v h) b47 (neg2 b8) (neg2 b33) b66 b6 b63 (neg2 b7) (neg2 b48)
  exact u3x3 (d1844 v h) (neg2 b62) b5 b11

theorem d3738 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 5 ∨ v 66 ∨ ¬ v 44 ∨ v 47 ∨ v 35 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : v 69 := u5x2 (d3041 v h) b32 b35 b66 (neg2 b92)
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  exact u6x6 (d2312 v h) (neg2 b30) (neg2 b29) (neg2 b34) b47 (neg2 b44) b5

theorem d3739 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 6 ∨ v 63 ∨ v 47 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b49 : ¬ v 49 := u7x0 (d3736 v h) b6 b63 b47 b35 (neg2 b33) (neg2 b92)
  have b62 : ¬ v 62 := u8x0 (d3737 v h) b49 b59 b6 b63 b47 (neg2 b33) (neg2 b92)
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b8 : ¬ v 8 := u3x2 (d1827 v h) (neg2 b43) (neg2 b46)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b19 : v 19 := u6x0 (d3730 v h) b61 b48 b62 (neg2 b64) b47
  have b32 : v 32 := u7x0 (d3738 v h) b5 b66 (neg2 b44) b47 b35 (neg2 b92)
  have b31 : ¬ v 31 := u4x0 h.g2.c495 (neg2 b32) (neg2 b45) (neg2 b46)
  have b18 : ¬ v 18 := u4x0 h.g1.c310 (neg2 b19) (neg2 b32) (neg2 b33)
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b21 : v 21 := u4x3 h.g4.c810 b18 b66 (neg2 b64)
  have b11 : v 11 := u3x1 (d1843 v h) b5 b65
  have b41 : ¬ v 41 := u6x0 (d2733 v h) (neg2 b33) b61 (neg2 b11) (neg2 b34) b59
  have b38 : v 38 := u4x0 h.g5.c1081 b63 b41 b65
  have b39 : ¬ v 39 := u4x1 h.g3.c537 (neg2 b38) (neg2 b45) (neg2 b46)
  have b37 : ¬ v 37 := u4x0 h.g3.c532 (neg2 b38) (neg2 b44) (neg2 b45)
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b42 : v 42 := u5x1 (d1555 v h) b39 b66 b74 (neg2 b11)
  have b40 : v 40 := u4x1 h.g5.c1066 b37 b59 b61
  exact u4x4 h.g1.c335 (neg2 b19) (neg2 b21) (neg2 b40) (neg2 b42)

theorem d3740 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 63 ∨ v 47 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b49 : ¬ v 49 := u7x0 (d3736 v h) b6 b63 b47 b35 (neg2 b33) (neg2 b92)
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b48 : v 48 := u7x0 (d3739 v h) b6 b63 b47 b35 (neg2 b33) (neg2 b92)
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b65 : v 65 := u3x1 (d1861 v h) b12 b6
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b32 : ¬ v 32 := u4x2 h.g1.c310 (neg2 b18) (neg2 b19) (neg2 b33)
  have b69 : v 69 := u5x2 (d3041 v h) b32 b35 b66 (neg2 b92)
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  exact u4x4 h.g2.c493 (neg2 b30) (neg2 b34) (neg2 b44) (neg2 b48)

theorem d3741 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 48 ∨ ¬ v 62 ∨ ¬ v 49 ∨ v 66 ∨ v 63 ∨ v 47 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b6 : v 6 := u6x0 (d3740 v h) b63 b47 b35 (neg2 b33) (neg2 b92)
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b32 : v 32 := u10x0 (d3720 v h) b8 b48 (neg2 b7) b66 (neg2 b88) b63 b47 b35 (neg2 b92)
  have b59 : v 59 := u11x5 (d3722 v h) b8 b48 (neg2 b62) b66 (neg2 b49) b63 b47 b35 (neg2 b33) (neg2 b92)
  have b18 : ¬ v 18 := u6x0 (d3721 v h) (neg2 b32) b61 (neg2 b7) (neg2 b64) (neg2 b33)
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b45 : ¬ v 45 := u4x2 h.g1.c246 (neg2 b6) (neg2 b14) (neg2 b49)
  exact u4x4 h.g6.c1189 b45 b63 b48 b65

theorem d3742 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 62 ∨ ¬ v 49 ∨ v 66 ∨ v 63 ∨ v 47 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b6 : v 6 := u6x0 (d3740 v h) b63 b47 b35 (neg2 b33) (neg2 b92)
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b8 : v 8 := u10x0 (d3741 v h) b48 (neg2 b62) (neg2 b49) b66 b63 b47 b35 (neg2 b33) (neg2 b92)
  have b11 : v 11 := u4x1 (d1740 v h) (neg2 b62) (neg2 b8) (neg2 b6)
  have b5 : ¬ v 5 := u4x0 h.g0.c12 (neg2 b7) (neg2 b6) (neg2 b8)
  have b75 : v 75 := u9x7 (d1565 v h) (neg2 b6) (neg2 b11) b63 b5 (neg2 b7) (neg2 b8) b60 (neg2 b92)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b45 : ¬ v 45 := u2x0 (d2531 v h) (neg2 b75)
  have b65 : v 65 := u4x3 h.g6.c1198 b45 (neg2 b75) b48
  have b32 : v 32 := u7x0 (d3738 v h) b5 b66 (neg2 b44) b47 b35 (neg2 b92)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  exact u4x4 h.g1.c310 (neg2 b18) (neg2 b19) (neg2 b32) (neg2 b33)

theorem d3743 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 48 ∨ ¬ v 7 ∨ ¬ v 49 ∨ ¬ v 6 ∨ v 47 ∨ v 89 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  have b45 : v 45 := u6x0 (d2414 v h) b89 (neg2 b76) (neg2 b7) b47 (neg2 b92)
  have b14 : ¬ v 14 := u4x1 h.g1.c246 (neg2 b6) (neg2 b45) (neg2 b49)
  have b12 : ¬ v 12 := u4x1 h.g1.c245 (neg2 b6) (neg2 b45) (neg2 b48)
  exact u3x3 (d1872 v h) b14 b12 b8

theorem d3744 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 49 ∨ v 66 ∨ v 63 ∨ v 47 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b6 : v 6 := u6x0 (d3740 v h) b63 b47 b35 (neg2 b33) (neg2 b92)
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b48 : v 48 := u9x0 (d3742 v h) (neg2 b62) (neg2 b49) b66 b63 b47 b35 (neg2 b33) (neg2 b92)
  have b8 : v 8 := u8x0 (d3743 v h) (neg2 b48) (neg2 b7) (neg2 b49) (neg2 b6) b47 b89 (neg2 b92)
  have b11 : v 11 := u4x1 (d1740 v h) (neg2 b62) (neg2 b8) (neg2 b6)
  have b5 : ¬ v 5 := u4x0 h.g0.c12 (neg2 b7) (neg2 b6) (neg2 b8)
  have b44 : ¬ v 44 := u3x0 (d1793 v h) (neg2 b11) (neg2 b48)
  have b75 : v 75 := u9x7 (d1565 v h) (neg2 b6) (neg2 b11) b63 b5 (neg2 b7) (neg2 b8) b60 (neg2 b92)
  exact u2x2 (d1883 v h) (neg2 b75) b44

theorem d3745 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 62 ∨ v 66 ∨ v 63 ∨ v 47 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b6 : v 6 := u6x0 (d3740 v h) b63 b47 b35 (neg2 b33) (neg2 b92)
  have b43 : v 43 := u4x0 h.g6.c1147 b47 b60 b62
  have b45 : ¬ v 45 := u3x0 (d1826 v h) (neg2 b43) (neg2 b6)
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b65 : v 65 := u5x2 (d3229 v h) b47 (neg2 b6) b62 b48
  have b75 : v 75 := u5x1 (d2903 v h) b45 (neg2 b88) b63 b48
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b32 : v 32 := u5x0 (d3041 v h) b35 b69 b66 (neg2 b92)
  exact u4x4 h.g1.c310 (neg2 b18) (neg2 b19) (neg2 b32) (neg2 b33)

theorem d3746 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 66 ∨ v 63 ∨ v 47 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b6 : v 6 := u6x0 (d3740 v h) b63 b47 b35 (neg2 b33) (neg2 b92)
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b62 : ¬ v 62 := u8x0 (d3744 v h) (neg2 b49) b66 b63 b47 b35 (neg2 b33) (neg2 b92)
  have b43 : v 43 := u4x0 h.g6.c1147 b47 b60 b62
  have b45 : ¬ v 45 := u3x0 (d1826 v h) (neg2 b43) (neg2 b6)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b48 : v 48 := u8x0 (d3745 v h) b62 b66 b63 b47 b35 (neg2 b33) (neg2 b92)
  have b8 : v 8 := u4x2 (d3247 v h) (neg2 b43) (neg2 b49) (neg2 b48)
  have b46 : ¬ v 46 := u3x1 (d1827 v h) (neg2 b43) (neg2 b8)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b75 : v 75 := u3x0 h.g8.c1447 b76 b77
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b13 : ¬ v 13 := u3x1 (d1794 v h) (neg2 b44) (neg2 b49)
  have b11 : ¬ v 11 := u3x1 (d1793 v h) (neg2 b44) (neg2 b48)
  exact u4x4 (d2561 v h) b13 (neg2 b6) (neg2 b8) b11

theorem d3747 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 7 ∨ ¬ v 48 ∨ v 49 ∨ v 66 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b44 : ¬ v 44 := u3x0 (d1793 v h) (neg2 b11) (neg2 b48)
  have b46 : ¬ v 46 := u4x2 h.g0.c122 (neg2 b7) (neg2 b11) (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  exact u5x5 (d3320 v h) b46 b75 (neg2 b92) b49 b66

theorem d3748 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 12 ∨ ¬ v 48 ∨ v 49 ∨ v 66 ∨ ¬ v 6 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b11 : ¬ v 11 := u6x0 (d3747 v h) (neg2 b7) (neg2 b48) b49 b66 (neg2 b92)
  have b5 : v 5 := u3x1 (d1844 v h) (neg2 b62) b11
  have b8 : ¬ v 8 := u4x2 (d1740 v h) (neg2 b62) b11 (neg2 b6)
  have b61 : ¬ v 61 := u5x0 (d2308 v h) (neg2 b5) (neg2 b7) b12 (neg2 b92)
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  exact u12x12 (d3396 v h) (neg2 b33) (neg2 b92) (neg2 b68) b61 (neg2 b14) b49 b66 (neg2 b6) (neg2 b5) b63 (neg2 b7) (neg2 b48)

theorem d3749 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 48 ∨ ¬ v 43 ∨ v 66 ∨ v 35 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : v 69 := u5x2 (d3041 v h) b32 b35 b66 (neg2 b92)
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  exact u4x4 h.g2.c488 (neg2 b29) (neg2 b34) (neg2 b43) (neg2 b48)

theorem d3750 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 14 ∨ v 61 ∨ ¬ v 32 ∨ ¬ v 48 ∨ v 49 ∨ v 66 ∨ ¬ v 6 ∨ ¬ v 64 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b11 : ¬ v 11 := u6x0 (d3747 v h) (neg2 b7) (neg2 b48) b49 b66 (neg2 b92)
  have b5 : ¬ v 5 := u12x8 (d3396 v h) (neg2 b33) (neg2 b92) (neg2 b68) b61 (neg2 b14) b49 b66 (neg2 b6) b63 (neg2 b7) (neg2 b48)
  have b18 : ¬ v 18 := u6x0 (d3721 v h) (neg2 b32) b61 (neg2 b7) (neg2 b64) (neg2 b33)
  have b65 : v 65 := u3x2 (d1843 v h) b5 b11
  exact u3x3 h.g8.c1440 (neg2 b92) (neg2 b65) b18

theorem d3751 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 61 ∨ ¬ v 32 ∨ v 62 ∨ ¬ v 43 ∨ v 49 ∨ v 66 ∨ ¬ v 64 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b19 : ¬ v 19 := u4x1 h.g1.c310 (neg2 b18) (neg2 b32) (neg2 b33)
  have b15 : v 15 := u4x0 h.g4.c772 b19 (neg2 b64) b62
  have b16 : v 16 := u4x0 h.g4.c799 b19 (neg2 b64) b61
  have b46 : ¬ v 46 := u4x3 h.g1.c339 (neg2 b15) (neg2 b18) (neg2 b43)
  have b44 : ¬ v 44 := u4x3 h.g1.c337 (neg2 b15) (neg2 b16) (neg2 b43)
  have b75 : v 75 := u5x1 (d3320 v h) b46 (neg2 b92) b49 b66
  exact u2x2 (d1883 v h) (neg2 b75) b44

theorem d3752 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 65 ∨ v 7 ∨ ¬ v 14 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u3x0 (d1843 v h) b11 b65
  have b13 : v 13 := u3x2 (d1854 v h) b7 b11
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d3754 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 29 ∨ v 34 ∨ v 62 ∨ ¬ v 6 ∨ ¬ v 88 ∨ v 63 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b26 : ¬ v 26 := u7x2 (d2238 v h) b34 b62 b63 b29 (neg2 b24) (neg2 b88)
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  exact u4x4 h.g4.c851 b22 b26 b60 (neg2 b68)

theorem d3755 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 13 ∨ ¬ v 11 ∨ ¬ v 19 ∨ ¬ v 21 ∨ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b37 : ¬ v 37 := u3x0 (d1788 v h) (neg2 b42) (neg2 b13)
  have b41 : ¬ v 41 := u4x2 h.g0.c105 (neg2 b11) (neg2 b13) (neg2 b42)
  have b40 : ¬ v 40 := u4x2 h.g1.c335 (neg2 b19) (neg2 b21) (neg2 b42)
  exact u4x4 h.g5.c1072 b37 b40 b41 b61

theorem d3756 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 32 ∨ ¬ v 43 ∨ v 49 ∨ v 66 ∨ ¬ v 6 ∨ ¬ v 88 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b45 : ¬ v 45 := u3x0 (d1826 v h) (neg2 b43) (neg2 b6)
  have b48 : v 48 := u4x2 h.g6.c1191 b45 b63 b49
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b62 : ¬ v 62 := u9x0 (d3748 v h) b12 (neg2 b48) b49 b66 (neg2 b6) b63 (neg2 b33) (neg2 b92)
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b7 : ¬ v 7 := u12x0 (d3750 v h) (neg2 b14) b61 (neg2 b32) (neg2 b48) b49 b66 (neg2 b6) (neg2 b64) b63 (neg2 b33) (neg2 b92)
  have b18 : ¬ v 18 := u10x0 (d3751 v h) b61 (neg2 b32) b62 (neg2 b43) b49 b66 (neg2 b64) (neg2 b33) (neg2 b92)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b21 : v 21 := u4x3 h.g4.c810 b18 b66 (neg2 b64)
  have b15 : ¬ v 15 := u3x2 (d1806 v h) (neg2 b21) (neg2 b14)
  have b19 : v 19 := u4x1 h.g4.c769 b15 b60 b62
  have b11 : v 11 := u5x0 (d3752 v h) b65 b7 (neg2 b14) (neg2 b6)
  have b44 : ¬ v 44 := u3x0 (d1793 v h) (neg2 b11) (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b34 : ¬ v 34 := u4x1 h.g2.c500 (neg2 b32) (neg2 b46) (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g2.c486 (neg2 b32) (neg2 b43) (neg2 b46)
  have b24 : ¬ v 24 := u8x0 (d3754 v h) b29 b34 b62 (neg2 b6) (neg2 b88) b63 (neg2 b68)
  have b67 : ¬ v 67 := u4x2 h.g4.c890 b24 b63 (neg2 b68)
  have b13 : v 13 := u3x0 (d1848 v h) b67 b7
  have b42 : ¬ v 42 := u6x0 (d3755 v h) (neg2 b13) (neg2 b11) (neg2 b19) (neg2 b21) b61
  have b39 : v 39 := u4x0 h.g6.c1104 b66 b67 b42
  have b40 : ¬ v 40 := u4x3 h.g2.c478 (neg2 b32) (neg2 b33) (neg2 b39)
  have b36 : ¬ v 36 := u4x0 h.g3.c528 (neg2 b39) (neg2 b43) (neg2 b46)
  exact u4x4 h.g5.c1039 b36 b40 b60 b62

theorem d3757 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 63 ∨ v 47 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b6 : v 6 := u6x0 (d3740 v h) b63 b47 b35 (neg2 b33) (neg2 b92)
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b49 : ¬ v 49 := u7x0 (d3746 v h) b66 b63 b47 b35 (neg2 b33) (neg2 b92)
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b45 : ¬ v 45 := u3x0 (d1826 v h) (neg2 b43) (neg2 b6)
  have b48 : v 48 := u4x2 h.g6.c1191 b45 b63 b49
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b62 : ¬ v 62 := u9x0 (d3748 v h) b12 (neg2 b48) b49 b66 (neg2 b6) b63 (neg2 b33) (neg2 b92)
  have b32 : v 32 := u6x0 (d3749 v h) (neg2 b48) (neg2 b43) b66 b35 (neg2 b92)
  have b8 : v 8 := u10x0 (d3756 v h) (neg2 b32) (neg2 b43) b49 b66 (neg2 b6) (neg2 b88) b63 (neg2 b33) (neg2 b92)
  have b18 : ¬ v 18 := u6x0 (d3136 v h) (neg2 b32) (neg2 b64) b62 (neg2 b33) (neg2 b8)
  have b31 : ¬ v 31 := u4x2 h.g0.c201 (neg2 b6) (neg2 b8) (neg2 b32)
  have b46 : ¬ v 46 := u3x1 (d1827 v h) (neg2 b43) (neg2 b8)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b75 : v 75 := u5x1 (d3320 v h) b46 (neg2 b92) b49 b66
  have b74 : ¬ v 74 := u7x0 (d3173 v h) (neg2 b6) (neg2 b32) (neg2 b34) (neg2 b92) b63 (neg2 b8)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b11 : ¬ v 11 := u3x1 (d1793 v h) (neg2 b44) (neg2 b48)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b5 : v 5 := u3x0 (d1843 v h) b11 b65
  have b13 : v 13 := u4x0 (d2561 v h) (neg2 b6) (neg2 b8) b11
  have b38 : v 38 := u4x0 h.g5.c1078 b63 (neg2 b73) b65
  exact u8x8 (d2276 v h) (neg2 b38) b72 (neg2 b8) (neg2 b92) (neg2 b13) (neg2 b5) (neg2 b6) b66

theorem d3758 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 49 ∨ v 12 ∨ v 11 ∨ ¬ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b14 : ¬ v 14 := u4x1 h.g1.c246 (neg2 b6) (neg2 b45) (neg2 b49)
  have b43 : ¬ v 43 := u3x1 (d1826 v h) (neg2 b45) (neg2 b6)
  have b8 : v 8 := u3x2 (d1872 v h) b14 b12
  have b62 : v 62 := u4x3 h.g6.c1147 b43 b47 b60
  exact u4x4 (d1740 v h) (neg2 b62) b11 (neg2 b8) (neg2 b6)

theorem d3759 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 27 ∨ v 75 ∨ ¬ v 22 ∨ ¬ v 88 ∨ v 63 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b48 : v 48 := u5x4 (d2903 v h) b45 b75 (neg2 b88) b63
  have b43 : v 43 := u4x0 (d2033 v h) b60 b76 b47
  exact u4x4 h.g2.c425 (neg2 b22) (neg2 b27) (neg2 b43) (neg2 b48)

theorem d3760 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 47 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b6 : v 6 := u6x0 (d3740 v h) b63 b47 b35 (neg2 b33) (neg2 b92)
  have b66 : v 66 := u6x0 (d3757 v h) b63 b47 b35 (neg2 b33) (neg2 b92)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b11 : ¬ v 11 := u5x2 (d1563 v h) (neg2 b66) (neg2 b6) b63 (neg2 b68)
  have b24 : ¬ v 24 := u3x1 (d1808 v h) (neg2 b22) (neg2 b6)
  have b27 : v 27 := u4x2 h.g4.c893 b24 b63 (neg2 b68)
  have b12 : ¬ v 12 := u3x2 (d1811 v h) (neg2 b27) (neg2 b22)
  have b45 : v 45 := u7x0 (d3759 v h) (neg2 b27) b75 (neg2 b22) (neg2 b88) b63 b47
  have b43 : ¬ v 43 := u3x1 (d1826 v h) (neg2 b45) (neg2 b6)
  have b49 : ¬ v 49 := u6x1 (d3758 v h) (neg2 b45) b12 b11 (neg2 b6) b47
  exact u4x4 h.g6.c1149 b43 b47 b60 b49

theorem d3761 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 49 ∨ v 6 ∨ ¬ v 32 ∨ ¬ v 63 ∨ v 47 ∨ v 89 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b45 : v 45 := u9x0 (d3269 v h) (neg2 b92) b89 b59 b47 b75 b6 b87 (neg2 b7)
  have b21 : v 21 := u4x3 h.g4.c819 b18 (neg2 b63) (neg2 b64)
  have b53 : v 53 := u7x0 (d2433 v h) b18 (neg2 b63) (neg2 b88) (neg2 b49) (neg2 b45) (neg2 b92)
  have b44 : ¬ v 44 := u4x2 h.g1.c347 (neg2 b16) (neg2 b21) (neg2 b49)
  have b51 : ¬ v 51 := u3x0 (d1797 v h) (neg2 b7) (neg2 b53)
  have b54 : ¬ v 54 := u4x3 h.g3.c520 (neg2 b32) (neg2 b33) (neg2 b53)
  have b61 : v 61 := u4x3 h.g6.c1174 b44 b47 b59
  have b8 : ¬ v 8 := u7x0 (d1478 v h) b59 (neg2 b53) b54 b60 (neg2 b7) b51
  exact u3x3 h.g8.c1439 (neg2 b92) (neg2 b61) b8

theorem d3762 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 6 ∨ ¬ v 32 ∨ ¬ v 63 ∨ v 47 ∨ v 89 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b7 : ¬ v 7 := u9x0 (d3761 v h) (neg2 b49) b6 (neg2 b32) (neg2 b63) b47 b89 (neg2 b33) (neg2 b92)
  have b62 : ¬ v 62 := u3x1 h.g8.c1438 (neg2 b92) b7
  have b43 : v 43 := u4x0 h.g6.c1147 b47 b60 b62
  have b21 : ¬ v 21 := u4x1 h.g1.c342 (neg2 b15) (neg2 b43) (neg2 b49)
  have b18 : v 18 := u4x0 h.g4.c810 b66 (neg2 b64) b21
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b48 : ¬ v 48 := u4x3 (d3267 v h) (neg2 b43) (neg2 b49) b6
  have b30 : ¬ v 30 := u4x2 h.g1.c302 (neg2 b16) (neg2 b18) (neg2 b32)
  exact u8x8 (d3077 v h) (neg2 b33) b30 (neg2 b18) (neg2 b63) (neg2 b92) b62 b8 b48

theorem d3763 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 32 ∨ ¬ v 63 ∨ v 47 ∨ v 89 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b49 : ¬ v 49 := u8x0 (d3762 v h) b6 (neg2 b32) (neg2 b63) b47 b89 (neg2 b33) (neg2 b92)
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  exact u4x4 h.g1.c337 (neg2 b15) (neg2 b16) (neg2 b43) (neg2 b44)

theorem d3764 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 7 ∨ v 48 ∨ ¬ v 49 ∨ ¬ v 63 ∨ v 47 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b13 : ¬ v 13 := u5x1 (d2964 v h) b47 b48 (neg2 b7) b8
  have b5 : ¬ v 5 := u7x4 (d2890 v h) (neg2 b92) b18 b47 (neg2 b7) b8 b48
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  have b64 : v 64 := u3x2 (d1839 v h) b13 b5
  have b21 : ¬ v 21 := u4x1 h.g1.c347 (neg2 b16) (neg2 b44) (neg2 b49)
  exact u4x4 h.g4.c819 b18 (neg2 b63) (neg2 b64) b21

theorem d3765 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 48 ∨ ¬ v 49 ∨ ¬ v 32 ∨ ¬ v 63 ∨ v 47 ∨ v 89 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b6 : v 6 := u7x0 (d3763 v h) (neg2 b32) (neg2 b63) b47 b89 (neg2 b33) (neg2 b92)
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b45 : v 45 := u4x0 h.g6.c1207 b47 b48 b65
  have b8 : v 8 := u7x0 (d3764 v h) (neg2 b7) b48 (neg2 b49) (neg2 b63) b47 (neg2 b92)
  have b52 : ¬ v 52 := u8x0 (d1542 v h) b78 (neg2 b45) b66 (neg2 b49) (neg2 b6) (neg2 b8) (neg2 b92)
  have b5 : ¬ v 5 := u4x0 h.g0.c12 (neg2 b7) (neg2 b6) (neg2 b8)
  have b87 : ¬ v 87 := u2x0 (d1885 v h) b5
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b53 : v 53 := u7x0 (d2433 v h) b18 (neg2 b63) (neg2 b88) (neg2 b49) (neg2 b45) (neg2 b92)
  have b79 : ¬ v 79 := u3x1 h.g7.c1411 (neg2 b88) b52
  have b54 : ¬ v 54 := u4x3 h.g3.c520 (neg2 b32) (neg2 b33) (neg2 b53)
  have b50 : ¬ v 50 := u3x2 (d1833 v h) (neg2 b8) (neg2 b53)
  exact u4x4 (d1672 v h) b50 b54 b79 b60

theorem d3766 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 49 ∨ ¬ v 32 ∨ ¬ v 63 ∨ v 47 ∨ v 89 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : v 6 := u7x0 (d3763 v h) (neg2 b32) (neg2 b63) b47 b89 (neg2 b33) (neg2 b92)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b7 : ¬ v 7 := u9x0 (d3765 v h) b48 (neg2 b49) (neg2 b32) (neg2 b63) b47 b89 (neg2 b33) (neg2 b92)
  have b62 : ¬ v 62 := u3x1 h.g8.c1438 (neg2 b92) b7
  have b65 : v 65 := u5x2 (d3229 v h) b47 (neg2 b6) b62 b48
  have b61 : v 61 := u6x3 (d3057 v h) b47 (neg2 b16) (neg2 b15) b62 b48
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b8 : v 8 := u3x2 h.g8.c1439 (neg2 b92) (neg2 b61)
  exact u3x3 (d1803 v h) (neg2 b15) (neg2 b18) (neg2 b8)

theorem d3767 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 49 ∨ ¬ v 32 ∨ ¬ v 63 ∨ v 47 ∨ v 89 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b48 : v 48 := u8x0 (d3766 v h) (neg2 b49) (neg2 b32) (neg2 b63) b47 b89 (neg2 b33) (neg2 b92)
  have b6 : v 6 := u7x0 (d3763 v h) (neg2 b32) (neg2 b63) b47 b89 (neg2 b33) (neg2 b92)
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b8 : v 8 := u8x0 (d3743 v h) (neg2 b48) (neg2 b7) (neg2 b49) (neg2 b6) b47 b89 (neg2 b92)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b5 : ¬ v 5 := u6x1 (d3529 v h) (neg2 b33) b89 (neg2 b63) (neg2 b7) (neg2 b48)
  have b11 : v 11 := u4x1 (d1740 v h) (neg2 b62) (neg2 b8) (neg2 b6)
  have b87 : ¬ v 87 := u2x0 (d1885 v h) b5
  have b46 : ¬ v 46 := u4x2 h.g0.c122 (neg2 b7) (neg2 b11) (neg2 b48)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b45 : v 45 := u6x0 (d2414 v h) b89 (neg2 b76) (neg2 b7) b47 (neg2 b92)
  have b52 : ¬ v 52 := u8x0 (d1542 v h) b78 (neg2 b45) b66 (neg2 b49) (neg2 b6) (neg2 b8) (neg2 b92)
  have b53 : v 53 := u7x0 (d2433 v h) b18 (neg2 b63) (neg2 b88) (neg2 b49) (neg2 b45) (neg2 b92)
  have b79 : ¬ v 79 := u3x1 h.g7.c1411 (neg2 b88) b52
  have b54 : ¬ v 54 := u4x3 h.g3.c520 (neg2 b32) (neg2 b33) (neg2 b53)
  have b50 : ¬ v 50 := u3x2 (d1833 v h) (neg2 b8) (neg2 b53)
  exact u4x4 (d1672 v h) b50 b54 b79 b60

theorem d3768 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 32 ∨ ¬ v 63 ∨ v 47 ∨ v 89 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b48 : v 48 := u8x0 (d3766 v h) (neg2 b49) (neg2 b32) (neg2 b63) b47 b89 (neg2 b33) (neg2 b92)
  have b62 : ¬ v 62 := u8x0 (d3767 v h) (neg2 b49) (neg2 b32) (neg2 b63) b47 b89 (neg2 b33) (neg2 b92)
  have b43 : v 43 := u4x0 h.g6.c1147 b47 b60 b62
  have b21 : ¬ v 21 := u4x1 h.g1.c342 (neg2 b15) (neg2 b43) (neg2 b49)
  have b8 : v 8 := u4x2 (d3247 v h) (neg2 b43) (neg2 b49) (neg2 b48)
  have b20 : ¬ v 20 := u4x1 h.g1.c341 (neg2 b15) (neg2 b43) (neg2 b48)
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  exact u4x4 h.g4.c822 b18 (neg2 b63) b20 b21

theorem d3769 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b63 : v 63 := u5x0 (d3760 v h) b47 b35 (neg2 b33) (neg2 b92)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b32 : v 32 := u4x0 (d2932 v h) b35 (neg2 b92) (neg2 b63)
  have b6 : v 6 := u7x0 (d3763 v h) (neg2 b32) (neg2 b63) b47 b89 (neg2 b33) (neg2 b92)
  have b49 : ¬ v 49 := u7x0 (d3768 v h) (neg2 b32) (neg2 b63) b47 b89 (neg2 b33) (neg2 b92)
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b45 : ¬ v 45 := u3x0 (d1826 v h) (neg2 b43) (neg2 b6)
  have b44 : ¬ v 44 := u4x3 h.g1.c337 (neg2 b15) (neg2 b16) (neg2 b43)
  have b8 : ¬ v 8 := u3x2 (d1827 v h) (neg2 b43) (neg2 b46)
  have b18 : ¬ v 18 := u4x1 h.g1.c339 (neg2 b15) (neg2 b43) (neg2 b46)
  have b64 : v 64 := u4x2 h.g6.c1203 b45 b47 b49
  have b59 : v 59 := u4x2 h.g6.c1176 b44 b47 b49
  have b21 : v 21 := u4x3 h.g4.c819 b18 (neg2 b63) (neg2 b64)
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  exact u3x3 (d1806 v h) (neg2 b21) (neg2 b14) (neg2 b15)

theorem d3770 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 11 ∨ v 66 ∨ v 35 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : v 69 := u5x2 (d3041 v h) b32 b35 b66 (neg2 b92)
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  exact u3x3 (d1781 v h) (neg2 b11) (neg2 b30) (neg2 b34)

theorem d3771 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 8 ∨ v 66 ∨ v 48 ∨ ¬ v 49 ∨ v 63 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b47 : v 47 := u4x0 (d3769 v h) b35 (neg2 b33) (neg2 b92)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b5 : ¬ v 5 := u8x5 (d2908 v h) (neg2 b92) (neg2 b49) b63 (neg2 b47) (neg2 b7) b8 b48
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  have b32 : v 32 := u5x0 (d3770 v h) (neg2 b11) b66 b35 (neg2 b92)
  have b34 : ¬ v 34 := u5x2 (d2372 v h) (neg2 b47) (neg2 b33) (neg2 b32) b66
  have b18 : ¬ v 18 := u6x0 (d3721 v h) (neg2 b32) b61 (neg2 b7) (neg2 b64) (neg2 b33)
  have b31 : v 31 := u4x0 h.g5.c975 b63 b34 b35
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b45 : ¬ v 45 := u4x2 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b47)
  exact u4x4 h.g6.c1189 b45 b63 b48 b65

theorem d3772 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 62 ∨ v 66 ∨ v 48 ∨ v 63 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b47 : v 47 := u4x0 (d3769 v h) b35 (neg2 b33) (neg2 b92)
  have b69 : v 69 := u5x2 (d3041 v h) b32 b35 b66 (neg2 b92)
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b75 : ¬ v 75 := u2x1 (d2864 v h) (neg2 b69)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b45 : v 45 := u5x0 (d2903 v h) b75 (neg2 b88) b63 b48
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  exact u8x8 (d3197 v h) (neg2 b54) (neg2 b34) (neg2 b47) (neg2 b45) (neg2 b88) b78 (neg2 b33) b63

theorem d3773 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 66 ∨ v 48 ∨ v 59 ∨ ¬ v 49 ∨ v 63 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b47 : v 47 := u4x0 (d3769 v h) b35 (neg2 b33) (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b62 : ¬ v 62 := u9x0 (d3771 v h) b8 b66 b48 (neg2 b49) b63 b35 (neg2 b33) (neg2 b92)
  have b32 : v 32 := u8x0 (d3772 v h) b62 b66 b48 b63 b35 (neg2 b33) (neg2 b92)
  have b34 : ¬ v 34 := u5x2 (d2372 v h) (neg2 b47) (neg2 b33) (neg2 b32) b66
  have b31 : v 31 := u4x0 h.g5.c975 b63 b34 b35
  have b45 : ¬ v 45 := u4x2 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b47)
  have b75 : v 75 := u5x1 (d2903 v h) b45 (neg2 b88) b63 b48
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b54 : v 54 := u6x0 (d2507 v h) b59 b60 b61 b62 (neg2 b75)
  exact u8x8 (d3058 v h) (neg2 b54) b78 (neg2 b32) (neg2 b49) (neg2 b33) (neg2 b47) b66 (neg2 b92)

theorem d3774 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 8 ∨ v 66 ∨ v 48 ∨ v 6 ∨ v 63 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b61 : ¬ v 61 := u8x0 (d3724 v h) (neg2 b8) b48 (neg2 b62) b66 b6 b63 (neg2 b92)
  have b18 : ¬ v 18 := u10x1 (d3723 v h) b61 (neg2 b8) b48 (neg2 b62) b66 b63 b35 (neg2 b33) (neg2 b92)
  have b5 : ¬ v 5 := u8x2 (d3088 v h) b61 (neg2 b7) (neg2 b33) (neg2 b92) b63 (neg2 b8) b48
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  have b12 : v 12 := u3x0 (d1861 v h) b65 b6
  exact u4x4 h.g0.c17 (neg2 b7) (neg2 b11) (neg2 b8) (neg2 b12)

theorem d3775 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 48 ∨ v 6 ∨ ¬ v 49 ∨ v 63 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b47 : v 47 := u4x0 (d3769 v h) b35 (neg2 b33) (neg2 b92)
  have b8 : v 8 := u9x0 (d3773 v h) b66 b48 b59 (neg2 b49) b63 b35 (neg2 b33) (neg2 b92)
  have b62 : ¬ v 62 := u9x0 (d3774 v h) (neg2 b8) b66 b48 b6 b63 b35 (neg2 b33) (neg2 b92)
  have b32 : v 32 := u8x0 (d3772 v h) b62 b66 b48 b63 b35 (neg2 b33) (neg2 b92)
  have b18 : ¬ v 18 := u6x0 (d3136 v h) (neg2 b32) (neg2 b64) b62 (neg2 b33) (neg2 b8)
  have b34 : ¬ v 34 := u5x2 (d2372 v h) (neg2 b47) (neg2 b33) (neg2 b32) b66
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b31 : v 31 := u4x0 h.g5.c975 b63 b34 b35
  have b45 : v 45 := u4x0 h.g6.c1189 b63 b48 b65
  exact u4x4 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b45) (neg2 b47)

theorem d3776 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 32 ∨ v 54 ∨ ¬ v 34 ∨ ¬ v 66 ∨ v 48 ∨ v 59 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 47 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b62 : v 62 := u6x4 (d1456 v h) b54 b59 b60 b61 (neg2 b66)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b5 : ¬ v 5 := u8x5 (d2908 v h) (neg2 b92) (neg2 b49) b63 (neg2 b47) (neg2 b7) b8 b48
  have b11 : ¬ v 11 := u4x1 h.g0.c80 (neg2 b7) (neg2 b32) (neg2 b34)
  exact u3x3 (d1844 v h) (neg2 b62) b5 b11

theorem d3777 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 6 ∨ ¬ v 49 ∨ v 63 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b47 : v 47 := u4x0 (d3769 v h) b35 (neg2 b33) (neg2 b92)
  have b66 : v 66 := u8x0 (d3775 v h) b48 b6 (neg2 b49) b63 b35 (neg2 b33) (neg2 b92)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b45 : v 45 := u5x0 (d2903 v h) b75 (neg2 b88) b63 b48
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b70 : ¬ v 70 := u4x2 h.g5.c972 b31 b63 b35
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b54 : ¬ v 54 := u8x0 (d3197 v h) (neg2 b34) (neg2 b47) (neg2 b45) (neg2 b88) b78 (neg2 b33) b63
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b8 : v 8 := u11x0 (d3776 v h) (neg2 b32) b54 (neg2 b34) (neg2 b66) b48 b59 (neg2 b49) b63 (neg2 b47) (neg2 b92)
  have b12 : ¬ v 12 := u4x1 h.g0.c206 (neg2 b8) (neg2 b32) (neg2 b34)
  have b65 : v 65 := u3x1 (d1861 v h) b12 b6
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  have b7 : ¬ v 7 := u6x1 (d2376 v h) (neg2 b65) (neg2 b92) (neg2 b33) (neg2 b34) (neg2 b32)
  have b62 : v 62 := u6x4 (d1456 v h) b54 b59 b60 b61 (neg2 b66)
  exact u3x3 h.g8.c1438 (neg2 b92) (neg2 b62) b7

theorem d3778 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 66 ∨ ¬ v 46 ∨ ¬ v 48 ∨ v 6 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b5 : ¬ v 5 := u7x3 (d3344 v h) (neg2 b49) (neg2 b66) b6 b63 (neg2 b7) (neg2 b48)
  have b11 : ¬ v 11 := u4x1 h.g0.c122 (neg2 b7) (neg2 b46) (neg2 b48)
  exact u3x3 (d1844 v h) (neg2 b62) b5 b11

theorem d3779 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 49 ∨ v 63 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b47 : v 47 := u4x0 (d3769 v h) b35 (neg2 b33) (neg2 b92)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b48 : v 48 := u7x0 (d3777 v h) b6 (neg2 b49) b63 b35 (neg2 b33) (neg2 b92)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d3267 v h) (neg2 b49) b6 (neg2 b48)
  have b31 : v 31 := u4x0 h.g5.c975 b63 b34 b35
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b45 : ¬ v 45 := u4x2 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b47)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b46 : v 46 := u3x2 h.g8.c1443 (neg2 b92) (neg2 b77)
  have b32 : ¬ v 32 := u4x0 h.g2.c499 (neg2 b33) (neg2 b46) (neg2 b47)
  have b66 : v 66 := u5x3 (d3041 v h) b32 b35 b69 (neg2 b92)
  have b54 : ¬ v 54 := u7x1 (d3404 v h) (neg2 b33) (neg2 b47) (neg2 b88) (neg2 b66) b63 (neg2 b48)
  have b62 : ¬ v 62 := u8x0 (d3778 v h) (neg2 b66) (neg2 b46) (neg2 b48) b6 (neg2 b49) b63 (neg2 b92)
  have b61 : v 61 := u6x3 (d1456 v h) b54 b59 b60 b62 (neg2 b66)
  have b8 : v 8 := u3x2 h.g8.c1439 (neg2 b92) (neg2 b61)
  have b12 : v 12 := u3x1 (d1862 v h) (neg2 b61) b6
  exact u4x4 h.g1.c248 (neg2 b8) (neg2 b12) (neg2 b46) (neg2 b48)

theorem d3780 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 48 ∨ ¬ v 6 ∨ ¬ v 49 ∨ ¬ v 88 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : ¬ v 43 := u3x0 (d1830 v h) (neg2 b49) (neg2 b14)
  have b45 : ¬ v 45 := u4x2 h.g1.c246 (neg2 b6) (neg2 b14) (neg2 b49)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  exact u5x5 (d2903 v h) b45 b75 (neg2 b88) b63 b48

theorem d3781 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 66 ∨ v 48 ∨ ¬ v 49 ∨ v 63 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b6 : v 6 := u6x0 (d3779 v h) (neg2 b49) b63 b35 (neg2 b33) (neg2 b92)
  have b14 : ¬ v 14 := u6x0 (d3780 v h) b48 (neg2 b6) (neg2 b49) (neg2 b88) b63
  have b59 : v 59 := u9x3 (d3773 v h) b8 b66 b48 (neg2 b49) b63 b35 (neg2 b33) (neg2 b92)
  exact u3x3 (d1869 v h) (neg2 b59) b14 b8

theorem d3782 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 8 ∨ v 66 ∨ ¬ v 6 ∨ v 63 ∨ ¬ v 47 ∨ v 35 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b34 : ¬ v 34 := u5x2 (d2372 v h) (neg2 b47) (neg2 b33) (neg2 b32) b66
  have b31 : ¬ v 31 := u4x2 h.g0.c201 (neg2 b6) (neg2 b8) (neg2 b32)
  exact u4x4 h.g5.c975 b31 b63 b34 b35

theorem d3783 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 48 ∨ ¬ v 49 ∨ v 63 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : v 6 := u6x0 (d3779 v h) (neg2 b49) b63 b35 (neg2 b33) (neg2 b92)
  have b47 : v 47 := u4x0 (d3769 v h) b35 (neg2 b33) (neg2 b92)
  have b8 : v 8 := u8x0 (d3781 v h) b66 b48 (neg2 b49) b63 b35 (neg2 b33) (neg2 b92)
  have b32 : ¬ v 32 := u8x0 (d3782 v h) (neg2 b8) b66 (neg2 b6) b63 (neg2 b47) b35 (neg2 b33)
  have b11 : ¬ v 11 := u5x1 (d3770 v h) b32 b66 b35 (neg2 b92)
  have b62 : v 62 := u8x1 (d3772 v h) b32 b66 b48 b63 b35 (neg2 b33) (neg2 b92)
  exact u4x4 (d1740 v h) (neg2 b62) b11 (neg2 b8) (neg2 b6)

theorem d3784 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 49 ∨ v 63 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u6x0 (d3779 v h) (neg2 b49) b63 b35 (neg2 b33) (neg2 b92)
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b47 : v 47 := u4x0 (d3769 v h) b35 (neg2 b33) (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b14 : ¬ v 14 := u6x0 (d3780 v h) b48 (neg2 b6) (neg2 b49) (neg2 b88) b63
  have b66 : v 66 := u7x0 (d3783 v h) b48 (neg2 b49) b63 b35 (neg2 b33) (neg2 b92)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b11 : ¬ v 11 := u5x2 (d1563 v h) (neg2 b66) (neg2 b6) b63 (neg2 b68)
  have b24 : ¬ v 24 := u3x1 (d1808 v h) (neg2 b22) (neg2 b6)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b45 : v 45 := u5x0 (d2903 v h) b75 (neg2 b88) b63 b48
  have b67 : ¬ v 67 := u4x2 h.g4.c890 b24 b63 (neg2 b68)
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b8 : v 8 := u3x2 (d1866 v h) b67 b14
  have b70 : ¬ v 70 := u4x2 h.g5.c972 b31 b63 b35
  have b62 : ¬ v 62 := u4x0 (d1740 v h) b11 (neg2 b8) (neg2 b6)
  have b13 : v 13 := u4x0 (d2561 v h) (neg2 b6) (neg2 b8) b11
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b5 : ¬ v 5 := u4x0 h.g0.c120 (neg2 b13) (neg2 b45) (neg2 b49)
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b65 : v 65 := u3x2 (d1843 v h) b5 b11
  have b18 : ¬ v 18 := u6x0 (d3136 v h) (neg2 b32) (neg2 b64) b62 (neg2 b33) (neg2 b8)
  exact u3x3 h.g8.c1440 (neg2 b92) (neg2 b65) b18

theorem d3785 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 76 ∨ ¬ v 31 ∨ ¬ v 48 ∨ ¬ v 6 ∨ ¬ v 49 ∨ ¬ v 47 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  have b8 : ¬ v 8 := u4x1 h.g0.c201 (neg2 b6) (neg2 b31) (neg2 b32)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b75 : v 75 := u3x0 h.g8.c1447 b76 b77
  exact u2x2 (d1877 v h) (neg2 b75) b43

theorem d3786 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 14 ∨ ¬ v 46 ∨ v 67 ∨ v 11 ∨ v 72 ∨ v 69 ∨ ¬ v 48 ∨ ¬ v 6 ∨ ¬ v 88 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b5 : v 5 := u3x1 (d1844 v h) (neg2 b62) b11
  exact u12x12 (d3410 v h) (neg2 b46) (neg2 b88) b67 (neg2 b92) (neg2 b14) b69 b72 (neg2 b6) (neg2 b5) b63 (neg2 b7) (neg2 b48)

theorem d3787 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 46 ∨ v 54 ∨ ¬ v 66 ∨ v 69 ∨ ¬ v 48 ∨ ¬ v 6 ∨ ¬ v 88 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x1 (d1808 v h) (neg2 b22) (neg2 b6)
  have b67 : ¬ v 67 := u4x2 h.g4.c890 b24 b63 (neg2 b68)
  have b11 : ¬ v 11 := u5x2 (d1563 v h) (neg2 b66) (neg2 b6) b63 (neg2 b68)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b14 : v 14 := u3x1 (d1866 v h) b67 b8
  have b62 : ¬ v 62 := u12x0 (d3786 v h) (neg2 b14) (neg2 b46) b67 b11 b72 b69 (neg2 b48) (neg2 b6) (neg2 b88) b63 (neg2 b92)
  have b50 : v 50 := u4x0 h.g6.c1255 b54 b60 b62
  have b51 : ¬ v 51 := u3x2 (d2269 v h) (neg2 b66) (neg2 b50)
  have b55 : ¬ v 55 := u5x2 (d1739 v h) (neg2 b66) (neg2 b68) (neg2 b6) (neg2 b50)
  exact u4x4 h.g7.c1288 b51 b54 b55 b61

theorem d3788 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 63 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b47 : v 47 := u4x0 (d3769 v h) b35 (neg2 b33) (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b6 : v 6 := u6x0 (d3779 v h) (neg2 b49) b63 b35 (neg2 b33) (neg2 b92)
  have b48 : v 48 := u6x0 (d3784 v h) (neg2 b49) b63 b35 (neg2 b33) (neg2 b92)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b31 : v 31 := u4x0 h.g5.c975 b63 b34 b35
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b45 : ¬ v 45 := u4x2 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b47)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b32 : ¬ v 32 := u9x0 (d3785 v h) b76 (neg2 b31) (neg2 b48) (neg2 b6) (neg2 b49) (neg2 b47) (neg2 b33) (neg2 b92)
  have b66 : v 66 := u5x3 (d3041 v h) b32 b35 b69 (neg2 b92)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b11 : ¬ v 11 := u5x2 (d1563 v h) (neg2 b66) (neg2 b6) b63 (neg2 b68)
  have b54 : ¬ v 54 := u7x1 (d3404 v h) (neg2 b33) (neg2 b47) (neg2 b88) (neg2 b66) b63 (neg2 b48)
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b46 : v 46 := u3x2 h.g8.c1443 (neg2 b92) (neg2 b77)
  have b8 : v 8 := u10x0 (d3787 v h) (neg2 b46) b54 (neg2 b66) b69 (neg2 b48) (neg2 b6) (neg2 b88) b63 (neg2 b92)
  have b62 : ¬ v 62 := u4x0 (d1740 v h) b11 (neg2 b8) (neg2 b6)
  have b50 : v 50 := u4x0 h.g6.c1255 b54 b60 b62
  have b55 : ¬ v 55 := u5x2 (d1739 v h) (neg2 b66) (neg2 b68) (neg2 b6) (neg2 b50)
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  exact u5x5 (d1990 v h) b52 (neg2 b88) b55 b63 b78

theorem d3789 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 48 ∨ v 63 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : v 47 := u4x0 (d3769 v h) b35 (neg2 b33) (neg2 b92)
  have b49 : ¬ v 49 := u5x0 (d3788 v h) b63 b35 (neg2 b33) (neg2 b92)
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b32 : ¬ v 32 := u5x3 (d2372 v h) (neg2 b47) (neg2 b33) (neg2 b34) b66
  have b11 : ¬ v 11 := u5x1 (d3770 v h) b32 b66 b35 (neg2 b92)
  have b62 : v 62 := u8x1 (d3772 v h) b32 b66 b48 b63 b35 (neg2 b33) (neg2 b92)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b5 : v 5 := u3x1 (d1844 v h) (neg2 b62) b11
  exact u6x6 (d2608 v h) b48 b49 b63 (neg2 b7) (neg2 b5) b66

theorem d3790 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 32 ∨ v 54 ∨ ¬ v 34 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b5 : ¬ v 5 := u6x2 (d2383 v h) (neg2 b92) (neg2 b7) b54 (neg2 b34) (neg2 b32)
  have b11 : ¬ v 11 := u4x1 h.g0.c80 (neg2 b7) (neg2 b32) (neg2 b34)
  exact u3x3 (d1844 v h) (neg2 b62) b5 b11

theorem d3791 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 62 ∨ v 54 ∨ ¬ v 66 ∨ ¬ v 88 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b50 : v 50 := u4x0 h.g6.c1255 b54 b60 b62
  have b51 : ¬ v 51 := u3x2 (d2269 v h) (neg2 b66) (neg2 b50)
  have b59 : v 59 := u6x1 (d1456 v h) b54 b60 b61 b62 (neg2 b66)
  have b6 : v 6 := u3x2 h.g7.c1406 (neg2 b88) (neg2 b59)
  have b55 : v 55 := u4x2 h.g7.c1288 b51 b54 b61
  exact u5x5 (d1739 v h) (neg2 b66) (neg2 b68) (neg2 b55) (neg2 b6) (neg2 b50)

theorem d3792 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 63 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b49 : ¬ v 49 := u5x0 (d3788 v h) b63 b35 (neg2 b33) (neg2 b92)
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b47 : v 47 := u4x0 (d3769 v h) b35 (neg2 b33) (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b70 : ¬ v 70 := u4x2 h.g5.c972 b31 b63 b35
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b66 : v 66 := u6x0 (d3789 v h) b48 b63 b35 (neg2 b33) (neg2 b92)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b54 : ¬ v 54 := u8x0 (d3197 v h) (neg2 b34) (neg2 b47) (neg2 b45) (neg2 b88) b78 (neg2 b33) b63
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b62 : ¬ v 62 := u5x0 (d3790 v h) (neg2 b32) b54 (neg2 b34) (neg2 b92)
  have b50 : v 50 := u4x0 h.g6.c1255 b54 b60 b62
  have b61 : v 61 := u6x0 (d3791 v h) b62 b54 (neg2 b66) (neg2 b88) (neg2 b68)
  have b8 : v 8 := u3x2 h.g8.c1439 (neg2 b92) (neg2 b61)
  have b12 : ¬ v 12 := u4x1 h.g0.c206 (neg2 b8) (neg2 b32) (neg2 b34)
  have b6 : v 6 := u3x2 (d1862 v h) (neg2 b61) b12
  have b55 : ¬ v 55 := u5x2 (d1739 v h) (neg2 b66) (neg2 b68) (neg2 b6) (neg2 b50)
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  exact u5x5 (d1990 v h) b52 (neg2 b88) b55 b63 b78

theorem d3793 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 63 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u4x0 (d3769 v h) b35 (neg2 b33) (neg2 b92)
  have b48 : v 48 := u5x0 (d3792 v h) b63 b35 (neg2 b33) (neg2 b92)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b31 : v 31 := u4x0 h.g5.c975 b63 b34 b35
  have b49 : ¬ v 49 := u5x0 (d3788 v h) b63 b35 (neg2 b33) (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b32 : v 32 := u4x0 h.g5.c1002 b66 b34 b35
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  have b75 : v 75 := u5x1 (d3320 v h) b46 (neg2 b92) b49 b66
  have b67 : v 67 := u4x2 h.g6.c1212 b46 b66 b49
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  exact u4x4 h.g1.c391 (neg2 b24) (neg2 b26) (neg2 b31) (neg2 b33)

theorem d3794 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 46 ∨ v 54 ∨ ¬ v 66 ∨ v 69 ∨ ¬ v 48 ∨ ¬ v 88 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b6 : ¬ v 6 := u10x6 (d3787 v h) b8 (neg2 b46) b54 (neg2 b66) b69 (neg2 b48) (neg2 b88) b63 (neg2 b92)
  have b62 : v 62 := u6x1 (d3791 v h) b61 b54 (neg2 b66) (neg2 b88) (neg2 b68)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b5 : ¬ v 5 := u7x3 (d3354 v h) (neg2 b33) (neg2 b66) b6 b63 (neg2 b7) (neg2 b48)
  have b11 : ¬ v 11 := u4x1 h.g0.c122 (neg2 b7) (neg2 b46) (neg2 b48)
  exact u3x3 (d1844 v h) (neg2 b62) b5 b11

theorem d3795 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ ¬ v 8 ∨ ¬ v 46 ∨ ¬ v 47 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  exact u6x6 (d2836 v h) (neg2 b18) (neg2 b65) b60 (neg2 b47) (neg2 b46) (neg2 b8)

theorem d3796 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b47 : v 47 := u4x0 (d3769 v h) b35 (neg2 b33) (neg2 b92)
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b49 : ¬ v 49 := u5x0 (d3788 v h) b63 b35 (neg2 b33) (neg2 b92)
  have b48 : v 48 := u5x0 (d3792 v h) b63 b35 (neg2 b33) (neg2 b92)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b31 : v 31 := u4x0 h.g5.c975 b63 b34 b35
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b45 : ¬ v 45 := u4x2 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b47)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b76 : ¬ v 76 := u4x2 h.g6.c1188 b45 b63 b49
  have b66 : v 66 := u5x0 (d3793 v h) b63 b35 (neg2 b33) (neg2 b92)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b54 : ¬ v 54 := u7x1 (d3404 v h) (neg2 b33) (neg2 b47) (neg2 b88) (neg2 b66) b63 (neg2 b48)
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b46 : v 46 := u3x2 h.g8.c1443 (neg2 b92) (neg2 b77)
  have b8 : v 8 := u10x0 (d3794 v h) (neg2 b46) b54 (neg2 b66) b69 (neg2 b48) (neg2 b88) b63 (neg2 b33) (neg2 b92)
  have b12 : ¬ v 12 := u4x1 h.g1.c248 (neg2 b8) (neg2 b46) (neg2 b48)
  have b65 : ¬ v 65 := u5x0 (d3795 v h) (neg2 b8) (neg2 b46) (neg2 b47) (neg2 b92)
  have b6 : v 6 := u3x2 (d1861 v h) b12 b65
  have b11 : ¬ v 11 := u5x2 (d1563 v h) (neg2 b66) (neg2 b6) b63 (neg2 b68)
  have b62 : ¬ v 62 := u4x0 (d1740 v h) b11 (neg2 b8) (neg2 b6)
  have b50 : v 50 := u4x0 h.g6.c1255 b54 b60 b62
  have b55 : ¬ v 55 := u5x2 (d1739 v h) (neg2 b66) (neg2 b68) (neg2 b6) (neg2 b50)
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  exact u5x5 (d1990 v h) b52 (neg2 b88) b55 b63 b78

theorem d3797 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 61 ∨ ¬ v 76 ∨ v 54 ∨ ¬ v 49 ∨ ¬ v 63 ∨ v 89 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b45 : v 45 := u3x2 h.g7.c1410 (neg2 b88) (neg2 b76)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b53 : v 53 := u7x0 (d2417 v h) b78 b66 (neg2 b88) (neg2 b49) (neg2 b45) (neg2 b92)
  have b51 : v 51 := u4x0 h.g6.c1282 b54 b59 b61
  have b50 : ¬ v 50 := u3x1 (d2263 v h) (neg2 b63) (neg2 b51)
  have b7 : ¬ v 7 := u3x1 (d1797 v h) (neg2 b51) (neg2 b53)
  have b62 : v 62 := u4x3 h.g6.c1255 b50 b54 b60
  exact u3x3 h.g8.c1438 (neg2 b92) (neg2 b62) b7

theorem d3798 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 8 ∨ v 40 ∨ v 48 ∨ ¬ v 76 ∨ ¬ v 49 ∨ ¬ v 63 ∨ ¬ v 47 ∨ v 89 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b5 : ¬ v 5 := u7x4 (d2944 v h) (neg2 b49) (neg2 b63) (neg2 b47) (neg2 b7) b8 b48
  have b87 : ¬ v 87 := u2x0 (d1885 v h) b5
  have b64 : v 64 := u3x2 (d1838 v h) b5 (neg2 b62)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b21 : v 21 := u4x3 h.g4.c819 b18 (neg2 b63) (neg2 b64)
  have b59 : v 59 := u11x5 (d2424 v h) b40 (neg2 b21) b72 (neg2 b16) (neg2 b88) (neg2 b49) (neg2 b76) b66 (neg2 b7) (neg2 b92)
  have b14 : ¬ v 14 := u3x1 (d1806 v h) (neg2 b21) (neg2 b15)
  exact u3x3 (d1869 v h) (neg2 b59) b14 b8

theorem d3799 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 48 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b47 : v 47 := u4x0 (d3769 v h) b35 (neg2 b33) (neg2 b92)
  have b63 : v 63 := u4x0 (d3796 v h) b35 (neg2 b33) (neg2 b92)
  have b40 : ¬ v 40 := u6x2 (d3231 v h) (neg2 b33) (neg2 b47) (neg2 b92) (neg2 b63) b48
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b32 : v 32 := u4x0 (d2932 v h) b35 (neg2 b92) (neg2 b63)
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b49 : v 49 := u5x3 (d3320 v h) b46 b75 (neg2 b92) b66
  have b54 : ¬ v 54 := u8x0 (d3058 v h) b78 (neg2 b32) (neg2 b49) (neg2 b33) (neg2 b47) b66 (neg2 b92)
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b6 : v 6 := u8x0 (d3797 v h) b61 (neg2 b76) b54 (neg2 b49) (neg2 b63) b89 (neg2 b92)
  have b62 : ¬ v 62 := u10x0 (d3798 v h) b8 b40 b48 (neg2 b76) (neg2 b49) (neg2 b63) (neg2 b47) b89 (neg2 b92)
  have b50 : v 50 := u4x0 h.g6.c1255 b54 b60 b62
  have b80 : v 80 := u9x1 (d3061 v h) b78 (neg2 b49) (neg2 b33) (neg2 b47) (neg2 b63) b61 (neg2 b92) b62
  have b36 : v 36 := u4x0 h.g5.c1039 b40 b60 b62
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  have b55 : v 55 := u4x2 h.g7.c1316 b52 b54 (neg2 b80)
  have b37 : ¬ v 37 := u3x1 (d1572 v h) (neg2 b63) (neg2 b36)
  have b41 : ¬ v 41 := u4x1 h.g3.c551 (neg2 b36) (neg2 b50) (neg2 b55)
  exact u4x4 h.g5.c1072 b37 b40 b41 b61

theorem d3800 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 7 ∨ v 18 ∨ v 40 ∨ ¬ v 76 ∨ ¬ v 49 ∨ ¬ v 63 ∨ v 89 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b64 : v 64 := u3x1 (d1855 v h) b65 b6
  have b59 : ¬ v 59 := u3x1 (d1858 v h) b65 b6
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b21 : v 21 := u4x3 h.g4.c819 b18 (neg2 b63) (neg2 b64)
  exact u11x11 (d2424 v h) b40 (neg2 b21) b72 (neg2 b16) (neg2 b88) b59 (neg2 b49) (neg2 b76) b66 (neg2 b7) (neg2 b92)

theorem d3801 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 8 ∨ v 40 ∨ ¬ v 76 ∨ v 54 ∨ ¬ v 49 ∨ ¬ v 63 ∨ v 89 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b6 : v 6 := u9x0 (d3800 v h) (neg2 b7) b18 b40 (neg2 b76) (neg2 b49) (neg2 b63) b89 (neg2 b92)
  have b11 : v 11 := u4x1 (d1740 v h) (neg2 b62) (neg2 b8) (neg2 b6)
  have b5 : ¬ v 5 := u4x0 h.g0.c12 (neg2 b7) (neg2 b6) (neg2 b8)
  have b87 : ¬ v 87 := u2x0 (d1885 v h) b5
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b45 : v 45 := u3x2 h.g7.c1410 (neg2 b88) (neg2 b76)
  have b53 : v 53 := u7x0 (d2417 v h) b78 b66 (neg2 b88) (neg2 b49) (neg2 b45) (neg2 b92)
  have b52 : ¬ v 52 := u8x0 (d1542 v h) b78 (neg2 b45) b66 (neg2 b49) (neg2 b6) (neg2 b8) (neg2 b92)
  have b55 : ¬ v 55 := u4x3 h.g0.c143 (neg2 b7) (neg2 b11) (neg2 b53)
  exact u4x4 h.g7.c1315 b52 b54 b55 b65

theorem d3802 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b63 : v 63 := u4x0 (d3796 v h) b35 (neg2 b33) (neg2 b92)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b47 : v 47 := u4x0 (d3769 v h) b35 (neg2 b33) (neg2 b92)
  have b32 : v 32 := u4x0 (d2932 v h) b35 (neg2 b92) (neg2 b63)
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b49 : v 49 := u5x3 (d3320 v h) b46 b75 (neg2 b92) b66
  have b54 : ¬ v 54 := u8x0 (d3058 v h) b78 (neg2 b32) (neg2 b49) (neg2 b33) (neg2 b47) b66 (neg2 b92)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b40 : ¬ v 40 := u6x2 (d3231 v h) (neg2 b33) (neg2 b47) (neg2 b92) (neg2 b63) b48
  have b8 : v 8 := u5x0 (d3799 v h) b48 b35 (neg2 b33) (neg2 b92)
  have b62 : ¬ v 62 := u9x0 (d3801 v h) (neg2 b8) b40 (neg2 b76) b54 (neg2 b49) (neg2 b63) b89 (neg2 b92)
  have b50 : v 50 := u4x0 h.g6.c1255 b54 b60 b62
  have b36 : v 36 := u4x0 h.g5.c1039 b40 b60 b62
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b39 : ¬ v 39 := u3x1 (d1821 v h) (neg2 b36) (neg2 b8)
  have b56 : v 56 := u5x1 (d2415 v h) b53 b78 b66 (neg2 b92)
  have b42 : v 42 := u5x1 (d2396 v h) b39 b66 b72 (neg2 b92)
  exact u4x4 h.g3.c552 (neg2 b36) (neg2 b42) (neg2 b50) (neg2 b56)

theorem d3803 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 8 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b63 : v 63 := u4x0 (d3796 v h) b35 (neg2 b33) (neg2 b92)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b47 : v 47 := u4x0 (d3769 v h) b35 (neg2 b33) (neg2 b92)
  have b32 : v 32 := u4x0 (d2932 v h) b35 (neg2 b92) (neg2 b63)
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  have b49 : v 49 := u5x3 (d3320 v h) b46 b75 (neg2 b92) b66
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b54 : ¬ v 54 := u8x0 (d3058 v h) b78 (neg2 b32) (neg2 b49) (neg2 b33) (neg2 b47) b66 (neg2 b92)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b6 : v 6 := u8x0 (d3797 v h) b61 (neg2 b76) b54 (neg2 b49) (neg2 b63) b89 (neg2 b92)
  have b48 : v 48 := u4x0 (d3802 v h) b35 (neg2 b33) (neg2 b92)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b5 : ¬ v 5 := u6x1 (d3529 v h) (neg2 b33) b89 (neg2 b63) (neg2 b7) (neg2 b48)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b87 : ¬ v 87 := u2x0 (d1885 v h) b5
  have b64 : v 64 := u3x2 (d1838 v h) b5 (neg2 b62)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b21 : v 21 := u4x3 h.g4.c819 b18 (neg2 b63) (neg2 b64)
  have b45 : v 45 := u3x2 h.g7.c1410 (neg2 b88) (neg2 b76)
  have b14 : ¬ v 14 := u3x1 (d1806 v h) (neg2 b21) (neg2 b15)
  have b12 : ¬ v 12 := u4x1 h.g1.c245 (neg2 b6) (neg2 b45) (neg2 b48)
  exact u3x3 (d1872 v h) b14 b12 b8

theorem d3804 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b63 : v 63 := u4x0 (d3796 v h) b35 (neg2 b33) (neg2 b92)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b47 : v 47 := u4x0 (d3769 v h) b35 (neg2 b33) (neg2 b92)
  have b32 : v 32 := u4x0 (d2932 v h) b35 (neg2 b92) (neg2 b63)
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b49 : v 49 := u5x3 (d3320 v h) b46 b75 (neg2 b92) b66
  have b54 : ¬ v 54 := u8x0 (d3058 v h) b78 (neg2 b32) (neg2 b49) (neg2 b33) (neg2 b47) b66 (neg2 b92)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b6 : v 6 := u8x0 (d3797 v h) b61 (neg2 b76) b54 (neg2 b49) (neg2 b63) b89 (neg2 b92)
  have b62 : ¬ v 62 := u5x0 (d3803 v h) b8 b35 (neg2 b33) (neg2 b92)
  have b50 : v 50 := u4x0 h.g6.c1255 b54 b60 b62
  have b80 : v 80 := u9x1 (d3061 v h) b78 (neg2 b49) (neg2 b33) (neg2 b47) (neg2 b63) b61 (neg2 b92) b62
  have b51 : ¬ v 51 := u3x2 (d2263 v h) (neg2 b63) (neg2 b50)
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  have b53 : v 53 := u3x2 h.g8.c1444 (neg2 b92) (neg2 b80)
  have b64 : v 64 := u4x2 h.g7.c1310 b52 b54 (neg2 b80)
  have b59 : v 59 := u4x2 h.g6.c1283 b51 b54 (neg2 b80)
  have b18 : ¬ v 18 := u4x1 h.g1.c360 (neg2 b15) (neg2 b50) (neg2 b53)
  have b21 : v 21 := u4x3 h.g4.c819 b18 (neg2 b63) (neg2 b64)
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  exact u3x3 (d1806 v h) (neg2 b21) (neg2 b14) (neg2 b15)

theorem d3805 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 48 ∨ ¬ v 49 ∨ ¬ v 32 ∨ v 66 ∨ ¬ v 47 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b42 : ¬ v 42 := u4x1 h.g3.c545 (neg2 b40) (neg2 b47) (neg2 b49)
  have b39 : ¬ v 39 := u4x2 h.g2.c478 (neg2 b32) (neg2 b33) (neg2 b40)
  have b41 : ¬ v 41 := u4x1 h.g3.c544 (neg2 b40) (neg2 b47) (neg2 b48)
  exact u4x4 h.g6.c1110 b39 b66 b41 b42

theorem d3806 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b89 : ¬ v 89 := u4x0 (d3719 v h) b35 (neg2 b33) (neg2 b92)
  have b47 : v 47 := u4x0 (d3769 v h) b35 (neg2 b33) (neg2 b92)
  have b63 : v 63 := u4x0 (d3796 v h) b35 (neg2 b33) (neg2 b92)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b32 : v 32 := u4x0 (d2932 v h) b35 (neg2 b92) (neg2 b63)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  have b49 : v 49 := u5x3 (d3320 v h) b46 b75 (neg2 b92) b66
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b54 : ¬ v 54 := u8x0 (d3058 v h) b78 (neg2 b32) (neg2 b49) (neg2 b33) (neg2 b47) b66 (neg2 b92)
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b48 : v 48 := u4x0 (d3802 v h) b35 (neg2 b33) (neg2 b92)
  have b8 : v 8 := u4x0 (d3804 v h) b35 (neg2 b33) (neg2 b92)
  have b40 : ¬ v 40 := u7x0 (d3805 v h) (neg2 b48) (neg2 b49) (neg2 b32) b66 (neg2 b47) (neg2 b33)
  have b62 : ¬ v 62 := u9x0 (d3801 v h) (neg2 b8) b40 (neg2 b76) b54 (neg2 b49) (neg2 b63) b89 (neg2 b92)
  have b50 : v 50 := u4x0 h.g6.c1255 b54 b60 b62
  have b36 : v 36 := u4x0 h.g5.c1039 b40 b60 b62
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b39 : ¬ v 39 := u3x1 (d1821 v h) (neg2 b36) (neg2 b8)
  have b56 : v 56 := u5x1 (d2415 v h) b53 b78 b66 (neg2 b92)
  have b42 : v 42 := u5x1 (d2396 v h) b39 b66 b72 (neg2 b92)
  exact u4x4 h.g3.c552 (neg2 b36) (neg2 b42) (neg2 b50) (neg2 b56)

theorem d3807 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 66 ∨ ¬ v 62 ∨ v 48 ∨ ¬ v 49 ∨ v 8 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b47 : ¬ v 47 := u4x2 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b49)
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  have b31 : v 31 := u11x4 (d2862 v h) (neg2 b89) b66 (neg2 b33) (neg2 b49) b63 b47 (neg2 b7) (neg2 b5) b8 b48
  exact u8x8 (d2883 v h) (neg2 b92) (neg2 b31) b63 b47 (neg2 b7) (neg2 b5) b8 b48

theorem d3808 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 88 ∨ ¬ v 62 ∨ ¬ v 44 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 35 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b30 : ¬ v 30 := u4x0 h.g2.c494 (neg2 b35) (neg2 b44) (neg2 b49)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b31 : ¬ v 31 := u4x0 h.g2.c498 (neg2 b35) (neg2 b45) (neg2 b49)
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b34 : v 34 := u5x1 (d3350 v h) b31 (neg2 b88) b69 b63
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b32 : ¬ v 32 := u4x2 h.g0.c80 (neg2 b7) (neg2 b11) (neg2 b34)
  exact u3x3 h.g8.c1441 (neg2 b92) (neg2 b71) b32

theorem d3809 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 72 ∨ v 66 ∨ v 48 ∨ ¬ v 49 ∨ v 61 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b42 : v 42 := u5x1 (d2396 v h) b39 b66 b72 (neg2 b92)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  exact u7x7 (d2593 v h) (neg2 b33) (neg2 b35) (neg2 b73) b48 (neg2 b42) (neg2 b49) b61

theorem d3810 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 62 ∨ v 48 ∨ ¬ v 49 ∨ v 8 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b47 : ¬ v 47 := u4x2 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b49)
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u9x0 (d3807 v h) b66 (neg2 b62) b48 (neg2 b49) b8 b63 (neg2 b33) (neg2 b92)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b45 : ¬ v 45 := u8x0 (d3808 v h) (neg2 b88) (neg2 b62) (neg2 b44) (neg2 b49) b63 (neg2 b35) (neg2 b92)
  have b75 : v 75 := u5x1 (d2903 v h) b45 (neg2 b88) b63 b48
  have b65 : v 65 := u4x3 h.g6.c1189 b45 b63 b48
  have b43 : v 43 := u7x4 (d2412 v h) b48 b45 b89 (neg2 b7) b47 (neg2 b92)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b39 : v 39 := u8x0 (d3809 v h) b72 b66 b48 (neg2 b49) b61 (neg2 b33) (neg2 b92)
  have b59 : ¬ v 59 := u3x0 (d1869 v h) b14 b8
  exact u6x6 (d3097 v h) (neg2 b39) b59 (neg2 b18) (neg2 b65) (neg2 b7) b61

theorem d3811 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 66 ∨ v 47 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b6 : v 6 := u5x2 (d3712 v h) b47 (neg2 b66) (neg2 b24) (neg2 b89)
  exact u3x3 (d1808 v h) (neg2 b22) (neg2 b24) (neg2 b6)

theorem d3812 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 48 ∨ ¬ v 49 ∨ v 8 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b47 : ¬ v 47 := u4x2 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b49)
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b66 : v 66 := u8x0 (d3810 v h) (neg2 b62) b48 (neg2 b49) b8 b63 (neg2 b33) (neg2 b92)
  have b43 : ¬ v 43 := u3x1 (d2318 v h) (neg2 b66) (neg2 b44)
  have b89 : ¬ v 89 := u4x0 (d3811 v h) (neg2 b66) b47 (neg2 b68)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b45 : v 45 := u7x1 (d2412 v h) b48 b89 (neg2 b7) b43 b47 (neg2 b92)
  exact u8x8 (d3808 v h) (neg2 b45) (neg2 b88) (neg2 b62) (neg2 b44) (neg2 b49) b63 (neg2 b35) (neg2 b92)

theorem d3813 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 59 ∨ ¬ v 43 ∨ v 62 ∨ ¬ v 44 ∨ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b37 : v 37 := u4x0 h.g5.c1066 b40 b59 b61
  have b36 : v 36 := u4x0 h.g5.c1039 b40 b60 b62
  exact u4x4 h.g3.c526 (neg2 b36) (neg2 b37) (neg2 b43) (neg2 b44)

theorem d3814 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 40 ∨ ¬ v 67 ∨ v 62 ∨ v 48 ∨ ¬ v 49 ∨ v 61 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b47 : ¬ v 47 := u4x2 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b49)
  have b66 : ¬ v 66 := u5x1 (d3108 v h) b47 b61 b62 b48
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  have b43 : v 43 := u4x0 h.g6.c1147 b47 b60 b62
  have b72 : ¬ v 72 := u3x0 (d3032 v h) (neg2 b44) (neg2 b43)
  have b39 : v 39 := u8x0 (d3809 v h) b72 b66 b48 (neg2 b49) b61 (neg2 b33) (neg2 b92)
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b38 : v 38 := u9x0 (d2627 v h) (neg2 b33) (neg2 b35) b48 (neg2 b49) (neg2 b89) b61 b63 b72
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b19 : ¬ v 19 := u4x1 h.g1.c331 (neg2 b18) (neg2 b39) (neg2 b40)
  have b6 : ¬ v 6 := u6x2 (d2562 v h) (neg2 b68) (neg2 b67) (neg2 b89) (neg2 b40) (neg2 b38)
  have b64 : ¬ v 64 := u6x4 (d3730 v h) b19 b61 b48 b62 b47
  exact u3x3 (d1857 v h) b14 b64 b6

theorem d3815 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 49 ∨ v 8 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b47 : ¬ v 47 := u4x2 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b49)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  have b30 : ¬ v 30 := u4x0 h.g2.c494 (neg2 b35) (neg2 b44) (neg2 b49)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b62 : ¬ v 62 := u7x0 (d3812 v h) b48 (neg2 b49) b8 b63 (neg2 b33) (neg2 b92)
  have b43 : v 43 := u4x0 h.g6.c1147 b47 b60 b62
  have b66 : ¬ v 66 := u5x1 (d3108 v h) b47 b61 b62 b48
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b72 : ¬ v 72 := u3x0 (d3032 v h) (neg2 b44) (neg2 b43)
  have b59 : ¬ v 59 := u3x0 (d1869 v h) b14 b8
  have b67 : v 67 := u3x0 (d1866 v h) b14 b8
  have b39 : v 39 := u8x0 (d3809 v h) b72 b66 b48 (neg2 b49) b61 (neg2 b33) (neg2 b92)
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b40 : v 40 := u6x0 (d3813 v h) b59 (neg2 b43) b62 (neg2 b44) b61
  have b32 : ¬ v 32 := u4x0 h.g2.c478 (neg2 b33) (neg2 b39) (neg2 b40)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b89 : ¬ v 89 := u10x0 (d3814 v h) (neg2 b40) (neg2 b67) b62 b48 (neg2 b49) b61 b63 (neg2 b33) (neg2 b92)
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b45 : ¬ v 45 := u4x2 h.g2.c498 (neg2 b31) (neg2 b35) (neg2 b49)
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b75 : v 75 := u5x1 (d2903 v h) b45 (neg2 b88) b63 b48
  exact u4x4 (d2567 v h) (neg2 b67) b26 (neg2 b68) (neg2 b75)

theorem d3816 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 8 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b47 : ¬ v 47 := u4x2 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b49)
  have b48 : v 48 := u6x0 (d3815 v h) (neg2 b49) b8 b63 (neg2 b33) (neg2 b92)
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b62 : v 62 := u4x3 h.g6.c1147 b43 b47 b60
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b44 : v 44 := u4x0 h.g6.c1177 b47 (neg2 b76) b61
  have b11 : ¬ v 11 := u3x1 (d1793 v h) (neg2 b44) (neg2 b48)
  have b5 : v 5 := u3x1 (d1844 v h) (neg2 b62) b11
  have b45 : ¬ v 45 := u3x2 (d1790 v h) (neg2 b44) (neg2 b5)
  have b89 : v 89 := u6x1 (d2414 v h) b45 (neg2 b76) (neg2 b7) b47 (neg2 b92)
  have b66 : v 66 := u10x5 (d3241 v h) (neg2 b89) b47 (neg2 b92) b8 (neg2 b33) (neg2 b5) b63 (neg2 b7) (neg2 b48)
  exact u4x4 (d3811 v h) (neg2 b89) (neg2 b66) b47 (neg2 b68)

theorem d3817 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 7 ∨ v 48 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b46 : v 46 := u4x0 h.g6.c1236 b47 b48 b49
  have b44 : v 44 := u4x0 h.g6.c1182 b47 b48 b49
  exact u3x3 (d1791 v h) (neg2 b44) (neg2 b7) (neg2 b46)

theorem d3818 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 62 ∨ v 48 ∨ v 8 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : ¬ v 49 := u5x0 (d3816 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b47 : v 47 := u4x0 (d3817 v h) (neg2 b7) b48 b49
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b5 : ¬ v 5 := u6x4 (d2608 v h) b48 b49 b63 (neg2 b7) b66
  have b89 : ¬ v 89 := u5x2 (d1594 v h) (neg2 b62) (neg2 b45) (neg2 b46) (neg2 b92)
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b69 : v 69 := u7x6 (d2797 v h) (neg2 b33) (neg2 b47) (neg2 b92) (neg2 b45) (neg2 b46) (neg2 b88)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b34 : ¬ v 34 := u3x2 (d1781 v h) (neg2 b11) (neg2 b30)
  have b59 : ¬ v 59 := u3x0 (d1869 v h) b14 b8
  have b65 : v 65 := u4x3 h.g5.c973 b31 b63 b34
  have b18 : ¬ v 18 := u5x1 (d3413 v h) (neg2 b46) b61 b59 (neg2 b7)
  exact u3x3 h.g8.c1440 (neg2 b92) (neg2 b65) b18

theorem d3819 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 23 ∨ ¬ v 62 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  exact u3x3 (d1772 v h) (neg2 b23) (neg2 b5) (neg2 b24)

theorem d3820 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 48 ∨ v 8 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : ¬ v 49 := u5x0 (d3816 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b47 : v 47 := u4x0 (d3817 v h) (neg2 b7) b48 b49
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b66 : v 66 := u7x0 (d3818 v h) (neg2 b62) b48 b8 b63 (neg2 b33) (neg2 b92)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b89 : ¬ v 89 := u4x0 (d3819 v h) (neg2 b23) (neg2 b62) (neg2 b68)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b34 : v 34 := u5x1 (d3350 v h) b31 (neg2 b88) b69 b63
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b54 : ¬ v 54 := u8x0 (d3197 v h) (neg2 b34) (neg2 b47) (neg2 b45) (neg2 b88) b78 (neg2 b33) b63
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  exact u5x5 (d3790 v h) (neg2 b62) (neg2 b32) b54 (neg2 b34) (neg2 b92)

theorem d3821 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 47 ∨ v 48 ∨ v 8 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b49 : ¬ v 49 := u5x0 (d3816 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b44 : v 44 := u4x0 h.g6.c1182 b47 b48 b49
  have b72 : ¬ v 72 := u3x0 (d3032 v h) (neg2 b44) (neg2 b43)
  have b62 : ¬ v 62 := u6x0 (d3820 v h) b48 b8 b63 (neg2 b33) (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b66 : ¬ v 66 := u5x1 (d3108 v h) b47 b61 b62 b48
  have b46 : v 46 := u4x0 h.g6.c1236 b47 b48 b49
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b14 : ¬ v 14 := u11x0 (d3033 v h) (neg2 b35) b72 (neg2 b45) (neg2 b46) b66 (neg2 b33) (neg2 b89) b63 (neg2 b92) b62
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b59 : ¬ v 59 := u3x0 (d1869 v h) b14 b8
  have b64 : v 64 := u3x1 (d1857 v h) b14 b6
  have b40 : v 40 := u6x0 (d3813 v h) b59 (neg2 b43) b62 (neg2 b44) b61
  have b19 : v 19 := u6x0 (d3730 v h) b61 b48 b62 (neg2 b64) b47
  have b42 : ¬ v 42 := u4x3 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b40)
  have b39 : ¬ v 39 := u4x2 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b40)
  exact u5x5 (d2428 v h) b39 b42 (neg2 b12) b66 (neg2 b92)

theorem d3822 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 48 ∨ v 8 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b62 : ¬ v 62 := u6x0 (d3820 v h) b48 b8 b63 (neg2 b33) (neg2 b92)
  have b49 : ¬ v 49 := u5x0 (d3816 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b44 : v 44 := u4x0 h.g6.c1182 b47 b48 b49
  have b66 : ¬ v 66 := u5x1 (d3108 v h) b47 b61 b62 b48
  have b72 : ¬ v 72 := u3x0 (d3032 v h) (neg2 b44) (neg2 b43)
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b89 : ¬ v 89 := u7x0 (d3821 v h) b47 b48 b8 b63 (neg2 b33) (neg2 b92)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b19 : v 19 := u6x0 (d3730 v h) b61 b48 b62 (neg2 b64) b47
  have b40 : v 40 := u6x0 (d3813 v h) b59 (neg2 b43) b62 (neg2 b44) b61
  have b21 : ¬ v 21 := u4x1 h.g1.c314 (neg2 b19) (neg2 b33) (neg2 b35)
  have b42 : ¬ v 42 := u4x3 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b40)
  have b18 : v 18 := u4x0 h.g4.c810 b66 (neg2 b64) b21
  have b39 : v 39 := u5x0 (d2396 v h) b42 b66 b72 (neg2 b92)
  exact u4x4 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39) (neg2 b40)

theorem d3823 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 19 ∨ v 26 ∨ ¬ v 89 ∨ v 66 ∨ v 62 ∨ v 48 ∨ v 49 ∨ v 8 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b15 : v 15 := u4x0 h.g4.c769 b19 b60 b62
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b22 : v 22 := u4x0 h.g4.c851 b26 b60 (neg2 b68)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b5 : ¬ v 5 := u6x4 (d2608 v h) b48 b49 b63 (neg2 b7) b66
  have b13 : ¬ v 13 := u9x3 (d3002 v h) (neg2 b92) (neg2 b89) (neg2 b65) b63 (neg2 b7) b62 b8 b48
  exact u9x9 (d3703 v h) b13 (neg2 b15) b19 (neg2 b22) b26 b5 (neg2 b18) (neg2 b65) (neg2 b68)

theorem d3824 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 66 ∨ v 48 ∨ v 8 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b49 : ¬ v 49 := u5x0 (d3816 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b47 : v 47 := u6x0 (d3822 v h) b48 b8 b63 (neg2 b33) (neg2 b92)
  have b62 : ¬ v 62 := u6x0 (d3820 v h) b48 b8 b63 (neg2 b33) (neg2 b92)
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b26 : ¬ v 26 := u4x1 h.g2.c433 (neg2 b24) (neg2 b45) (neg2 b47)
  have b19 : ¬ v 19 := u4x1 h.g1.c352 (neg2 b18) (neg2 b46) (neg2 b47)
  have b22 : v 22 := u4x0 h.g4.c851 b26 b60 (neg2 b68)
  have b15 : v 15 := u4x0 h.g4.c769 b19 b60 b62
  have b7 : ¬ v 7 := u11x0 (d3823 v h) b19 b26 (neg2 b89) b66 b62 b48 b49 b8 b63 (neg2 b92)
  have b14 : ¬ v 14 := u12x0 (d3038 v h) (neg2 b35) (neg2 b46) (neg2 b45) b66 (neg2 b47) (neg2 b33) (neg2 b89) b63 (neg2 b92) b7 b62
  have b13 : ¬ v 13 := u11x6 (d3047 v h) (neg2 b33) (neg2 b89) (neg2 b65) b63 (neg2 b92) (neg2 b68) b7 b62 b8 b48
  have b59 : ¬ v 59 := u3x0 (d1869 v h) b14 b8
  have b5 : v 5 := u9x5 (d3703 v h) b13 (neg2 b15) b19 (neg2 b22) b26 (neg2 b18) (neg2 b65) (neg2 b68)
  exact u6x6 (d2679 v h) (neg2 b68) (neg2 b45) b49 (neg2 b89) b59 (neg2 b5)

theorem d3825 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 48 ∨ v 8 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b47 : v 47 := u6x0 (d3822 v h) b48 b8 b63 (neg2 b33) (neg2 b92)
  have b62 : ¬ v 62 := u6x0 (d3820 v h) b48 b8 b63 (neg2 b33) (neg2 b92)
  have b49 : ¬ v 49 := u5x0 (d3816 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b89 : ¬ v 89 := u7x0 (d3824 v h) b66 b48 b8 b63 (neg2 b33) (neg2 b92)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b69 : v 69 := u7x6 (d2797 v h) (neg2 b33) (neg2 b47) (neg2 b92) (neg2 b45) (neg2 b46) (neg2 b88)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  exact u8x8 (d3064 v h) (neg2 b54) (neg2 b35) (neg2 b46) (neg2 b33) b78 (neg2 b47) b66 (neg2 b92)

theorem d3826 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 66 ∨ ¬ v 47 ∨ v 62 ∨ ¬ v 45 ∨ v 49 ∨ v 61 ∨ v 63 ∨ ¬ v 35 ∨ ¬ v 33 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b54 : ¬ v 54 := u8x0 (d2008 v h) (neg2 b45) (neg2 b47) (neg2 b33) (neg2 b89) (neg2 b35) b63 b78
  have b6 : ¬ v 6 := u6x3 (d1551 v h) (neg2 b24) (neg2 b47) (neg2 b45) b60 (neg2 b68)
  have b59 : v 59 := u8x2 (d3484 v h) (neg2 b24) b61 (neg2 b33) b49 (neg2 b66) (neg2 b89) b63
  have b50 : v 50 := u4x0 h.g6.c1255 b54 b60 b62
  have b14 : v 14 := u4x3 h.g3.c702 b6 b63 (neg2 b59)
  have b52 : ¬ v 52 := u4x3 h.g2.c443 (neg2 b22) (neg2 b24) (neg2 b50)
  exact u7x7 (d2996 v h) b52 b54 b78 (neg2 b14) (neg2 b89) b63 b62

theorem d3827 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 8 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : ¬ v 49 := u5x0 (d3816 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b62 : ¬ v 62 := u6x0 (d3820 v h) b48 b8 b63 (neg2 b33) (neg2 b92)
  have b47 : v 47 := u6x0 (d3822 v h) b48 b8 b63 (neg2 b33) (neg2 b92)
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b66 : v 66 := u6x0 (d3825 v h) b48 b8 b63 (neg2 b33) (neg2 b92)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b89 : ¬ v 89 := u11x0 (d3826 v h) (neg2 b66) (neg2 b47) b62 (neg2 b45) b49 b61 b63 (neg2 b35) (neg2 b33) (neg2 b68)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b54 : v 54 := u6x2 (d3791 v h) b61 b62 (neg2 b66) (neg2 b88) (neg2 b68)
  have b34 : v 34 := u5x1 (d3350 v h) b31 (neg2 b88) b69 b63
  exact u8x8 (d3197 v h) (neg2 b54) (neg2 b34) (neg2 b47) (neg2 b45) (neg2 b88) b78 (neg2 b33) b63

theorem d3828 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 12 ∨ ¬ v 62 ∨ v 8 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b48 : v 48 := u5x0 (d3827 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b49 : ¬ v 49 := u5x0 (d3816 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b11 : ¬ v 11 := u6x0 (d3747 v h) (neg2 b7) (neg2 b48) b49 b66 (neg2 b92)
  have b6 : ¬ v 6 := u9x5 (d3748 v h) (neg2 b62) b12 (neg2 b48) b49 b66 b63 (neg2 b33) (neg2 b92)
  have b5 : v 5 := u3x1 (d1844 v h) (neg2 b62) b11
  exact u9x9 (d3246 v h) (neg2 b92) b8 (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)

theorem d3829 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 62 ∨ v 8 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b48 : v 48 := u5x0 (d3827 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b49 : ¬ v 49 := u5x0 (d3816 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b66 : v 66 := u7x0 (d3828 v h) b12 (neg2 b62) b8 b63 (neg2 b33) (neg2 b92)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b89 : ¬ v 89 := u4x0 (d3811 v h) (neg2 b66) b47 (neg2 b68)
  have b44 : ¬ v 44 := u3x2 (d2318 v h) (neg2 b66) (neg2 b43)
  have b27 : ¬ v 27 := u4x1 h.g2.c425 (neg2 b22) (neg2 b43) (neg2 b48)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : v 59 := u4x2 h.g6.c1176 b44 b47 b49
  have b24 : v 24 := u4x0 h.g5.c902 (neg2 b66) b27 (neg2 b68)
  have b6 : v 6 := u3x2 h.g7.c1406 (neg2 b88) (neg2 b59)
  exact u3x3 (d1808 v h) (neg2 b22) (neg2 b24) (neg2 b6)

theorem d3830 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 62 ∨ v 8 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b48 : v 48 := u5x0 (d3827 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b49 : ¬ v 49 := u5x0 (d3816 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b11 : ¬ v 11 := u6x0 (d3747 v h) (neg2 b7) (neg2 b48) b49 b66 (neg2 b92)
  have b5 : v 5 := u3x1 (d1844 v h) (neg2 b62) b11
  have b6 : v 6 := u9x4 (d3246 v h) (neg2 b92) b8 (neg2 b33) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b14 : ¬ v 14 := u12x4 (d3396 v h) (neg2 b33) (neg2 b92) (neg2 b68) b61 b49 b66 (neg2 b6) (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b59 : v 59 := u11x3 (d3381 v h) (neg2 b92) (neg2 b33) b61 b49 b66 (neg2 b6) (neg2 b5) b63 (neg2 b7) (neg2 b48)
  exact u3x3 (d1869 v h) (neg2 b59) b14 b8

theorem d3831 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 8 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b48 : v 48 := u5x0 (d3827 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b49 : ¬ v 49 := u5x0 (d3816 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b47 : v 47 := u6x0 (d3829 v h) (neg2 b62) b8 b63 (neg2 b33) (neg2 b92)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b66 : v 66 := u6x0 (d3830 v h) (neg2 b62) b8 b63 (neg2 b33) (neg2 b92)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b89 : ¬ v 89 := u4x0 (d3819 v h) (neg2 b23) (neg2 b62) (neg2 b68)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b31 : v 31 := u5x0 (d3350 v h) b34 (neg2 b88) b69 b63
  have b54 : ¬ v 54 := u7x1 (d3404 v h) (neg2 b33) (neg2 b47) (neg2 b88) (neg2 b66) b63 (neg2 b48)
  have b45 : ¬ v 45 := u4x2 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b47)
  have b46 : ¬ v 46 := u10x1 (d3794 v h) b8 b54 (neg2 b66) b69 (neg2 b48) (neg2 b88) b63 (neg2 b33) (neg2 b92)
  have b76 : ¬ v 76 := u4x2 h.g6.c1188 b45 b63 b49
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d3832 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 89 ∨ v 47 ∨ v 66 ∨ v 8 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b49 : ¬ v 49 := u5x0 (d3816 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b62 : ¬ v 62 := u5x0 (d3831 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b48 : v 48 := u5x0 (d3827 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b64 : v 64 := u4x2 h.g6.c1203 b45 b47 b49
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b54 : ¬ v 54 := u8x0 (d2852 v h) (neg2 b19) b78 (neg2 b35) b66 (neg2 b18) (neg2 b92) (neg2 b33)
  have b50 : v 50 := u4x0 h.g6.c1255 b54 b60 b62
  have b51 : ¬ v 51 := u4x3 h.g3.c568 (neg2 b43) (neg2 b44) (neg2 b50)
  have b55 : ¬ v 55 := u4x3 h.g3.c572 (neg2 b43) (neg2 b48) (neg2 b50)
  exact u4x4 h.g7.c1288 b51 b54 b55 b61

theorem d3833 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 47 ∨ v 66 ∨ v 8 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b48 : v 48 := u5x0 (d3827 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b49 : ¬ v 49 := u5x0 (d3816 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b62 : ¬ v 62 := u5x0 (d3831 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b45 : v 45 := u8x0 (d3832 v h) (neg2 b89) b47 b66 b8 b63 (neg2 b33) (neg2 b92)
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b72 : v 72 := u11x2 (d3033 v h) (neg2 b14) (neg2 b35) (neg2 b45) (neg2 b46) b66 (neg2 b33) (neg2 b89) b63 (neg2 b92) b62
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b39 : ¬ v 39 := u4x1 h.g3.c528 (neg2 b36) (neg2 b43) (neg2 b46)
  have b41 : ¬ v 41 := u4x1 h.g3.c530 (neg2 b36) (neg2 b43) (neg2 b48)
  have b42 : ¬ v 42 := u3x1 (d1824 v h) (neg2 b36) (neg2 b14)
  exact u4x4 h.g6.c1110 b39 b66 b41 b42

theorem d3835 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 47 ∨ v 66 ∨ v 8 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u7x0 (d3833 v h) b47 b66 b8 b63 (neg2 b33) (neg2 b92)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b48 : v 48 := u5x0 (d3827 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b49 : ¬ v 49 := u5x0 (d3816 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b32 : ¬ v 32 := u10x1 (d3756 v h) b8 (neg2 b43) b49 b66 (neg2 b6) (neg2 b88) b63 (neg2 b33) (neg2 b92)
  have b71 : v 71 := u5x1 (d1622 v h) (neg2 b35) (neg2 b6) (neg2 b14) (neg2 b88)
  exact u3x3 h.g8.c1441 (neg2 b92) (neg2 b71) b32

theorem d3836 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 66 ∨ v 8 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b62 : ¬ v 62 := u5x0 (d3831 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b48 : v 48 := u5x0 (d3827 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b49 : ¬ v 49 := u5x0 (d3816 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b89 : ¬ v 89 := u7x0 (d3833 v h) b47 b66 b8 b63 (neg2 b33) (neg2 b92)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b6 : ¬ v 6 := u7x0 (d3835 v h) b47 b66 b8 b63 (neg2 b33) (neg2 b92)
  have b65 : v 65 := u3x1 (d1861 v h) b12 b6
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b40 : v 40 := u6x0 (d3813 v h) b59 (neg2 b43) b62 (neg2 b44) b61
  have b72 : ¬ v 72 := u3x0 (d3032 v h) (neg2 b44) (neg2 b43)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b39 : ¬ v 39 := u4x2 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b40)
  exact u8x8 (d2988 v h) b72 b39 (neg2 b14) (neg2 b35) b66 (neg2 b33) (neg2 b92) b62

theorem d3837 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 89 ∨ v 66 ∨ v 8 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b62 : ¬ v 62 := u5x0 (d3831 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b48 : v 48 := u5x0 (d3827 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b49 : ¬ v 49 := u5x0 (d3816 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b64 : v 64 := u4x2 h.g6.c1185 b45 b63 b49
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b54 : ¬ v 54 := u8x0 (d2852 v h) (neg2 b19) b78 (neg2 b35) b66 (neg2 b18) (neg2 b92) (neg2 b33)
  have b50 : v 50 := u4x0 h.g6.c1255 b54 b60 b62
  have b51 : ¬ v 51 := u4x3 h.g3.c568 (neg2 b43) (neg2 b44) (neg2 b50)
  have b55 : ¬ v 55 := u4x3 h.g3.c572 (neg2 b43) (neg2 b48) (neg2 b50)
  exact u4x4 h.g7.c1288 b51 b54 b55 b61

theorem d3838 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 66 ∨ v 8 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b47 : v 47 := u6x0 (d3836 v h) b66 b8 b63 (neg2 b33) (neg2 b92)
  have b62 : ¬ v 62 := u5x0 (d3831 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b48 : v 48 := u5x0 (d3827 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b49 : ¬ v 49 := u5x0 (d3816 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b45 : v 45 := u7x0 (d3837 v h) (neg2 b89) b66 b8 b63 (neg2 b33) (neg2 b92)
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b26 : ¬ v 26 := u4x1 h.g2.c433 (neg2 b24) (neg2 b45) (neg2 b47)
  have b27 : ¬ v 27 := u4x1 h.g2.c434 (neg2 b24) (neg2 b45) (neg2 b48)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b22 : v 22 := u4x0 h.g4.c851 b26 b60 (neg2 b68)
  have b23 : v 23 := u4x0 h.g4.c884 b26 b27 (neg2 b68)
  have b20 : ¬ v 20 := u4x1 h.g1.c353 (neg2 b18) (neg2 b46) (neg2 b48)
  have b19 : ¬ v 19 := u4x1 h.g1.c352 (neg2 b18) (neg2 b46) (neg2 b47)
  have b16 : v 16 := u4x0 h.g4.c803 b19 b20 (neg2 b65)
  have b15 : v 15 := u4x0 h.g4.c769 b19 b60 b62
  exact u4x4 h.g1.c274 (neg2 b15) (neg2 b16) (neg2 b22) (neg2 b23)

theorem d3839 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 46 ∨ ¬ v 88 ∨ v 34 ∨ ¬ v 47 ∨ v 66 ∨ v 62 ∨ ¬ v 48 ∨ v 61 ∨ v 63 ∨ ¬ v 35 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b20 : ¬ v 20 := u4x1 h.g1.c353 (neg2 b18) (neg2 b46) (neg2 b48)
  have b19 : ¬ v 19 := u4x1 h.g1.c352 (neg2 b18) (neg2 b46) (neg2 b47)
  have b16 : v 16 := u4x0 h.g4.c802 b19 b20 b61
  have b15 : v 15 := u4x0 h.g4.c769 b19 b60 b62
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b39 : ¬ v 39 := u7x0 (d2176 v h) (neg2 b48) (neg2 b47) (neg2 b46) b62 (neg2 b18) (neg2 b15)
  have b31 : v 31 := u5x0 (d3350 v h) b34 (neg2 b88) b69 b63
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b42 : v 42 := u5x1 (d2396 v h) b39 b66 b72 (neg2 b92)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b38 : ¬ v 38 := u4x2 h.g2.c477 (neg2 b31) (neg2 b35) (neg2 b42)
  exact u3x3 h.g7.c1409 (neg2 b88) (neg2 b73) b38

theorem d3840 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 59 ∨ v 66 ∨ v 8 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u6x0 (d3838 v h) b66 b8 b63 (neg2 b33) (neg2 b92)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b48 : v 48 := u5x0 (d3827 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b47 : v 47 := u6x0 (d3836 v h) b66 b8 b63 (neg2 b33) (neg2 b92)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b62 : ¬ v 62 := u5x0 (d3831 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b21 : v 21 := u4x3 h.g4.c810 b18 b66 (neg2 b64)
  have b31 : v 31 := u4x0 h.g5.c973 b63 b34 b65
  have b19 : ¬ v 19 := u4x0 h.g1.c314 (neg2 b21) (neg2 b33) (neg2 b35)
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b15 : v 15 := u4x0 h.g4.c769 b19 b60 b62
  have b16 : v 16 := u4x0 h.g4.c799 b19 (neg2 b64) b61
  have b14 : ¬ v 14 := u3x1 (d1806 v h) (neg2 b21) (neg2 b15)
  have b67 : v 67 := u3x0 (d1866 v h) b14 b8
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b26 : ¬ v 26 := u7x2 (d2238 v h) b34 b62 b63 b29 (neg2 b24) (neg2 b88)
  have b23 : ¬ v 23 := u7x0 (d2354 v h) b26 (neg2 b24) (neg2 b88) (neg2 b15) (neg2 b16) (neg2 b68)
  exact u4x4 h.g4.c878 b23 b26 b59 (neg2 b68)

theorem d3841 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 66 ∨ v 8 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u6x0 (d3838 v h) b66 b8 b63 (neg2 b33) (neg2 b92)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b48 : v 48 := u5x0 (d3827 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b47 : v 47 := u6x0 (d3836 v h) b66 b8 b63 (neg2 b33) (neg2 b92)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b62 : ¬ v 62 := u5x0 (d3831 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b49 : ¬ v 49 := u5x0 (d3816 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b18 : v 18 := u7x0 (d3840 v h) b59 b66 b8 b63 (neg2 b33) (neg2 b92)
  have b46 : ¬ v 46 := u12x1 (d3839 v h) (neg2 b18) (neg2 b88) b34 (neg2 b47) b66 b62 (neg2 b48) b61 b63 (neg2 b35) (neg2 b92)
  have b75 : v 75 := u5x1 (d3320 v h) b46 (neg2 b92) b49 b66
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b54 : v 54 := u6x0 (d2507 v h) b59 b60 b61 b62 (neg2 b75)
  have b31 : v 31 := u5x0 (d3350 v h) b34 (neg2 b88) b69 b63
  exact u8x8 (d3351 v h) (neg2 b54) (neg2 b31) (neg2 b47) (neg2 b88) (neg2 b33) b78 b63 (neg2 b48)

theorem d3842 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 8 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b48 : v 48 := u5x0 (d3827 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b47 : v 47 := u6x0 (d3836 v h) b66 b8 b63 (neg2 b33) (neg2 b92)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b89 : ¬ v 89 := u6x0 (d3838 v h) b66 b8 b63 (neg2 b33) (neg2 b92)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : v 59 := u6x0 (d3841 v h) b66 b8 b63 (neg2 b33) (neg2 b92)
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b6 : v 6 := u3x2 h.g7.c1406 (neg2 b88) (neg2 b59)
  have b31 : ¬ v 31 := u4x2 h.g0.c204 (neg2 b6) (neg2 b14) (neg2 b35)
  have b71 : v 71 := u5x1 (d1622 v h) (neg2 b35) (neg2 b6) (neg2 b14) (neg2 b88)
  exact u4x4 h.g5.c974 b31 b63 b34 (neg2 b71)

theorem d3843 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 66 ∨ ¬ v 48 ∨ v 49 ∨ v 87 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b89 : ¬ v 89 := u4x0 (d3811 v h) (neg2 b66) b47 (neg2 b68)
  have b44 : ¬ v 44 := u3x2 (d2318 v h) (neg2 b66) (neg2 b43)
  have b27 : ¬ v 27 := u4x1 h.g2.c425 (neg2 b22) (neg2 b43) (neg2 b48)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : v 59 := u4x2 h.g6.c1176 b44 b47 b49
  have b24 : v 24 := u4x0 h.g5.c902 (neg2 b66) b27 (neg2 b68)
  have b6 : v 6 := u3x2 h.g7.c1406 (neg2 b88) (neg2 b59)
  exact u3x3 (d1808 v h) (neg2 b22) (neg2 b24) (neg2 b6)

theorem d3844 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 47 ∨ ¬ v 66 ∨ v 62 ∨ v 49 ∨ v 61 ∨ v 63 ∨ ¬ v 35 ∨ ¬ v 33 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b45 : ¬ v 45 := u11x4 (d3826 v h) (neg2 b89) (neg2 b66) (neg2 b47) b62 b49 b61 b63 (neg2 b35) (neg2 b33) (neg2 b68)
  exact u5x5 (d2007 v h) b45 b75 b49 (neg2 b89) b63

theorem d3845 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b49 : ¬ v 49 := u5x0 (d3816 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b48 : v 48 := u5x0 (d3827 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b62 : ¬ v 62 := u5x0 (d3831 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b66 : v 66 := u5x0 (d3842 v h) b8 b63 (neg2 b33) (neg2 b92)
  have b47 : v 47 := u6x0 (d3843 v h) (neg2 b66) (neg2 b48) b49 b87 (neg2 b68)
  have b89 : ¬ v 89 := u10x0 (d3844 v h) (neg2 b47) (neg2 b66) b62 b49 b61 b63 (neg2 b35) (neg2 b33) (neg2 b68)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b54 : v 54 := u6x2 (d3791 v h) b61 b62 (neg2 b66) (neg2 b88) (neg2 b68)
  exact u7x7 (d3404 v h) (neg2 b33) (neg2 b54) (neg2 b47) (neg2 b88) (neg2 b66) b63 (neg2 b48)

theorem d3846 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 7 ∨ v 66 ∨ v 48 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : v 8 := u4x0 (d3845 v h) b63 (neg2 b33) (neg2 b92)
  have b61 : v 61 := u8x0 (d3088 v h) (neg2 b7) (neg2 b5) (neg2 b33) (neg2 b92) b63 (neg2 b8) b48
  exact u8x8 (d3111 v h) (neg2 b7) (neg2 b5) b66 (neg2 b61) (neg2 b92) b63 (neg2 b8) b48

theorem d3847 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 62 ∨ ¬ v 49 ∨ v 66 ∨ v 48 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b8 : v 8 := u4x0 (d3845 v h) b63 (neg2 b33) (neg2 b92)
  have b5 : ¬ v 5 := u7x0 (d3846 v h) (neg2 b7) b66 b48 b63 (neg2 b33) (neg2 b92)
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  have b12 : ¬ v 12 := u4x3 h.g0.c17 (neg2 b7) (neg2 b11) (neg2 b8)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u3x0 h.g7.c1413 (neg2 b62) b5
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u3x2 (d1838 v h) b5 (neg2 b62)
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b47 : ¬ v 47 := u4x2 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b49)
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  have b45 : ¬ v 45 := u8x0 (d3808 v h) (neg2 b88) (neg2 b62) (neg2 b44) (neg2 b49) b63 (neg2 b35) (neg2 b92)
  have b75 : v 75 := u5x1 (d2903 v h) b45 (neg2 b88) b63 b48
  have b65 : v 65 := u4x3 h.g6.c1189 b45 b63 b48
  have b43 : v 43 := u7x4 (d2412 v h) b48 b45 b89 (neg2 b7) b47 (neg2 b92)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b39 : v 39 := u8x0 (d3809 v h) b72 b66 b48 (neg2 b49) b61 (neg2 b33) (neg2 b92)
  have b74 : ¬ v 74 := u6x0 (d1546 v h) (neg2 b11) (neg2 b19) (neg2 b18) (neg2 b7) (neg2 b92)
  have b6 : v 6 := u3x2 (d1863 v h) b14 b12
  have b38 : ¬ v 38 := u4x2 h.g0.c222 (neg2 b6) (neg2 b8) (neg2 b39)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  exact u3x3 h.g7.c1409 (neg2 b88) (neg2 b73) b38

theorem d3848 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 49 ∨ v 66 ∨ v 48 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b8 : v 8 := u4x0 (d3845 v h) b63 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b5 : ¬ v 5 := u7x0 (d3846 v h) (neg2 b7) b66 b48 b63 (neg2 b33) (neg2 b92)
  have b89 : ¬ v 89 := u3x0 h.g7.c1413 (neg2 b62) b5
  have b64 : v 64 := u3x2 (d1838 v h) b5 (neg2 b62)
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b61 : v 61 := u8x0 (d3847 v h) (neg2 b62) (neg2 b49) b66 b48 b63 (neg2 b33) (neg2 b92)
  have b6 : v 6 := u8x5 (d3724 v h) (neg2 b61) (neg2 b8) b48 (neg2 b62) b66 b63 (neg2 b92)
  have b75 : v 75 := u9x7 (d1565 v h) (neg2 b6) (neg2 b11) b63 b5 (neg2 b7) (neg2 b8) b60 (neg2 b92)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b45 : ¬ v 45 := u2x0 (d2531 v h) (neg2 b75)
  have b65 : v 65 := u4x3 h.g6.c1198 b45 (neg2 b75) b48
  have b50 : ¬ v 50 := u8x5 (d2242 v h) (neg2 b92) b5 (neg2 b61) (neg2 b44) (neg2 b62) (neg2 b88) b63
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b54 : ¬ v 54 := u8x0 (d2852 v h) (neg2 b19) b78 (neg2 b35) b66 (neg2 b18) (neg2 b92) (neg2 b33)
  have b74 : ¬ v 74 := u6x0 (d1546 v h) (neg2 b11) (neg2 b19) (neg2 b18) (neg2 b7) (neg2 b92)
  have b79 : v 79 := u4x2 (d1672 v h) b50 b54 b60
  have b56 : v 56 := u4x3 h.g6.c1257 b50 b54 b60
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b52 : v 52 := u3x2 h.g7.c1411 (neg2 b88) (neg2 b79)
  have b42 : v 42 := u8x0 (d3122 v h) (neg2 b73) b72 (neg2 b6) b66 (neg2 b92) b63 (neg2 b8)
  have b38 : v 38 := u3x2 h.g7.c1409 (neg2 b88) (neg2 b73)
  exact u4x4 h.g3.c561 (neg2 b38) (neg2 b42) (neg2 b52) (neg2 b56)

theorem d3849 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 18 ∨ v 62 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b19 : v 19 := u4x1 h.g4.c769 b15 b60 b62
  have b36 : ¬ v 36 := u3x0 (d1821 v h) (neg2 b39) (neg2 b8)
  have b40 : ¬ v 40 := u4x3 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39)
  exact u4x4 h.g5.c1039 b36 b40 b60 b62

theorem d3850 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 39 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 66 ∨ v 48 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b47 : ¬ v 47 := u4x2 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b49)
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  have b72 : v 72 := u8x1 (d3809 v h) b39 b66 b48 (neg2 b49) b61 (neg2 b33) (neg2 b92)
  exact u3x3 (d3032 v h) (neg2 b72) (neg2 b44) (neg2 b43)

theorem d3851 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 49 ∨ v 66 ∨ v 48 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b47 : ¬ v 47 := u4x2 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b49)
  have b62 : ¬ v 62 := u7x0 (d3848 v h) (neg2 b49) b66 b48 b63 (neg2 b33) (neg2 b92)
  have b43 : v 43 := u4x0 h.g6.c1147 b47 b60 b62
  have b8 : v 8 := u4x0 (d3845 v h) b63 (neg2 b33) (neg2 b92)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b53 : ¬ v 53 := u5x4 (d1495 v h) (neg2 b18) (neg2 b8) b60 b62
  have b19 : v 19 := u4x1 h.g4.c769 b15 b60 b62
  have b39 : ¬ v 39 := u4x0 (d3849 v h) (neg2 b18) b62 (neg2 b8)
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b61 : v 61 := u8x0 (d3850 v h) b39 (neg2 b43) (neg2 b49) b66 b48 (neg2 b33) (neg2 b92)
  have b6 : v 6 := u3x2 h.g7.c1414 (neg2 b89) (neg2 b61)
  have b72 : v 72 := u12x0 (d3125 v h) (neg2 b35) (neg2 b43) (neg2 b49) b74 (neg2 b6) b66 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8)
  have b78 : ¬ v 78 := u2x0 (d1616 v h) (neg2 b72)
  have b56 : v 56 := u5x1 (d2415 v h) b53 b78 b66 (neg2 b92)
  have b54 : ¬ v 54 := u8x0 (d2852 v h) (neg2 b19) b78 (neg2 b35) b66 (neg2 b18) (neg2 b92) (neg2 b33)
  have b50 : ¬ v 50 := u4x2 h.g3.c573 (neg2 b43) (neg2 b49) (neg2 b56)
  exact u4x4 h.g6.c1255 b50 b54 b60 b62

theorem d3853 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 49 ∨ v 66 ∨ v 48 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u7x0 (d3851 v h) (neg2 b49) b66 b48 b63 (neg2 b33) (neg2 b92)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b47 : ¬ v 47 := u4x2 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b49)
  have b62 : ¬ v 62 := u7x0 (d3848 v h) (neg2 b49) b66 b48 b63 (neg2 b33) (neg2 b92)
  have b43 : v 43 := u4x0 h.g6.c1147 b47 b60 b62
  have b29 : ¬ v 29 := u4x0 h.g2.c489 (neg2 b35) (neg2 b43) (neg2 b49)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b8 : v 8 := u4x0 (d3845 v h) b63 (neg2 b33) (neg2 b92)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b53 : ¬ v 53 := u5x4 (d1495 v h) (neg2 b18) (neg2 b8) b60 b62
  have b32 : ¬ v 32 := u6x1 (d3136 v h) (neg2 b18) (neg2 b64) b62 (neg2 b33) (neg2 b8)
  have b19 : v 19 := u4x1 h.g4.c769 b15 b60 b62
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b45 : ¬ v 45 := u4x2 h.g2.c498 (neg2 b31) (neg2 b35) (neg2 b49)
  have b75 : v 75 := u5x1 (d2903 v h) b45 (neg2 b88) b63 b48
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b56 : v 56 := u5x1 (d2415 v h) b53 b78 b66 (neg2 b92)
  have b54 : ¬ v 54 := u8x0 (d2852 v h) (neg2 b19) b78 (neg2 b35) b66 (neg2 b18) (neg2 b92) (neg2 b33)
  have b50 : ¬ v 50 := u4x2 h.g3.c573 (neg2 b43) (neg2 b49) (neg2 b56)
  exact u4x4 h.g6.c1255 b50 b54 b60 b62

theorem d3854 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 66 ∨ v 48 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b47 : ¬ v 47 := u4x2 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b49)
  have b62 : ¬ v 62 := u7x0 (d3848 v h) (neg2 b49) b66 b48 b63 (neg2 b33) (neg2 b92)
  have b43 : v 43 := u4x0 h.g6.c1147 b47 b60 b62
  have b89 : ¬ v 89 := u7x0 (d3851 v h) (neg2 b49) b66 b48 b63 (neg2 b33) (neg2 b92)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b18 : ¬ v 18 := u7x0 (d3853 v h) (neg2 b49) b66 b48 b63 (neg2 b33) (neg2 b92)
  have b21 : v 21 := u4x3 h.g4.c810 b18 b66 (neg2 b64)
  have b19 : ¬ v 19 := u4x0 h.g1.c314 (neg2 b21) (neg2 b33) (neg2 b35)
  have b15 : ¬ v 15 := u4x0 h.g1.c342 (neg2 b21) (neg2 b43) (neg2 b49)
  exact u4x4 h.g4.c769 b15 b19 b60 b62

theorem d3855 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 48 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b8 : v 8 := u4x0 (d3845 v h) b63 (neg2 b33) (neg2 b92)
  have b49 : ¬ v 49 := u6x0 (d3854 v h) b66 b48 b63 (neg2 b33) (neg2 b92)
  have b6 : ¬ v 6 := u7x1 (d3161 v h) b49 b66 (neg2 b92) b63 (neg2 b8) b48
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b43 : ¬ v 43 := u3x0 (d1827 v h) (neg2 b46) (neg2 b8)
  have b47 : v 47 := u4x1 h.g6.c1149 b43 b60 b49
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b32 : ¬ v 32 := u4x0 h.g2.c499 (neg2 b33) (neg2 b46) (neg2 b47)
  have b65 : ¬ v 65 := u5x0 (d3795 v h) (neg2 b8) (neg2 b46) (neg2 b47) (neg2 b92)
  have b34 : v 34 := u4x2 h.g5.c973 b31 b63 b65
  have b70 : ¬ v 70 := u4x2 h.g5.c970 b31 b63 b65
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b12 : v 12 := u3x0 (d1861 v h) b65 b6
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b29 : ¬ v 29 := u3x2 (d1817 v h) (neg2 b34) (neg2 b12)
  exact u2x2 (d1875 v h) (neg2 b69) b29

theorem d3856 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 48 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b66 : v 66 := u5x0 (d3855 v h) b48 b63 (neg2 b33) (neg2 b92)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b8 : v 8 := u4x0 (d3845 v h) b63 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b47 : ¬ v 47 := u4x2 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b49)
  have b89 : ¬ v 89 := u4x0 (d3811 v h) (neg2 b66) b47 (neg2 b68)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b45 : v 45 := u5x0 (d2903 v h) b75 (neg2 b88) b63 b48
  have b31 : ¬ v 31 := u4x0 h.g2.c498 (neg2 b35) (neg2 b45) (neg2 b49)
  have b34 : v 34 := u5x1 (d3350 v h) b31 (neg2 b88) b69 b63
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b14 : ¬ v 14 := u4x1 h.g0.c207 (neg2 b8) (neg2 b32) (neg2 b35)
  have b12 : ¬ v 12 := u4x1 h.g0.c206 (neg2 b8) (neg2 b32) (neg2 b34)
  have b6 : v 6 := u3x2 (d1863 v h) b14 b12
  have b11 : ¬ v 11 := u5x2 (d1563 v h) (neg2 b66) (neg2 b6) b63 (neg2 b68)
  exact u6x6 (d3758 v h) (neg2 b45) (neg2 b49) b12 b11 (neg2 b6) b47

theorem d3857 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 48 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : ¬ v 49 := u5x0 (d3856 v h) b48 b63 (neg2 b33) (neg2 b92)
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b66 : v 66 := u5x0 (d3855 v h) b48 b63 (neg2 b33) (neg2 b92)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b89 : ¬ v 89 := u4x0 (d3819 v h) (neg2 b23) (neg2 b62) (neg2 b68)
  have b47 : v 47 := u4x0 (d3817 v h) (neg2 b7) b48 b49
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b34 : v 34 := u5x1 (d3350 v h) b31 (neg2 b88) b69 b63
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b54 : ¬ v 54 := u8x0 (d3197 v h) (neg2 b34) (neg2 b47) (neg2 b45) (neg2 b88) b78 (neg2 b33) b63
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b32 : ¬ v 32 := u5x1 (d3790 v h) (neg2 b62) b54 (neg2 b34) (neg2 b92)
  exact u3x3 h.g8.c1441 (neg2 b92) (neg2 b71) b32

theorem d3858 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 49 ∨ v 48 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b46 : v 46 := u4x0 h.g6.c1236 b47 b48 b49
  exact u3x3 (d1827 v h) (neg2 b43) (neg2 b46) (neg2 b8)

theorem d3859 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 47 ∨ v 62 ∨ v 49 ∨ ¬ v 66 ∨ v 63 ∨ ¬ v 35 ∨ ¬ v 33 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b61 : v 61 := u10x5 (d3844 v h) (neg2 b89) (neg2 b47) (neg2 b66) b62 b49 b63 (neg2 b35) (neg2 b33) (neg2 b68)
  exact u4x4 (d3135 v h) (neg2 b89) (neg2 b22) (neg2 b61) (neg2 b68)

theorem d3860 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b8 : v 8 := u4x0 (d3845 v h) b63 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b66 : v 66 := u5x0 (d3855 v h) b48 b63 (neg2 b33) (neg2 b92)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b49 : ¬ v 49 := u5x0 (d3856 v h) b48 b63 (neg2 b33) (neg2 b92)
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b62 : ¬ v 62 := u5x0 (d3857 v h) b48 b63 (neg2 b33) (neg2 b92)
  have b47 : v 47 := u4x0 (d3858 v h) b49 b48 (neg2 b8)
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b89 : ¬ v 89 := u9x0 (d3859 v h) (neg2 b47) b62 b49 (neg2 b66) b63 (neg2 b35) (neg2 b33) (neg2 b68)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b34 : v 34 := u5x1 (d3350 v h) b31 (neg2 b88) b69 b63
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b54 : ¬ v 54 := u8x0 (d3197 v h) (neg2 b34) (neg2 b47) (neg2 b45) (neg2 b88) b78 (neg2 b33) b63
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b50 : v 50 := u4x0 h.g6.c1255 b54 b60 b62
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b14 : ¬ v 14 := u4x1 h.g0.c207 (neg2 b8) (neg2 b32) (neg2 b35)
  have b12 : ¬ v 12 := u4x1 h.g0.c206 (neg2 b8) (neg2 b32) (neg2 b34)
  have b18 : ¬ v 18 := u6x0 (d3136 v h) (neg2 b32) (neg2 b64) b62 (neg2 b33) (neg2 b8)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b6 : v 6 := u3x2 (d1863 v h) b14 b12
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  exact u4x4 h.g7.c1294 b52 b63 (neg2 b79) b65

theorem d3861 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 62 ∨ v 66 ∨ v 47 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b48 : v 48 := u4x0 (d3860 v h) b63 (neg2 b33) (neg2 b92)
  have b8 : v 8 := u4x0 (d3845 v h) b63 (neg2 b33) (neg2 b92)
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  have b6 : v 6 := u9x5 (d3696 v h) (neg2 b62) (neg2 b48) b63 b47 b66 (neg2 b89) (neg2 b33) (neg2 b92)
  exact u4x4 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d3862 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 88 ∨ v 66 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b48 : v 48 := u4x0 (d3860 v h) b63 (neg2 b33) (neg2 b92)
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b34 : ¬ v 34 := u4x0 h.g2.c504 (neg2 b35) (neg2 b48) (neg2 b49)
  have b31 : ¬ v 31 := u4x0 h.g2.c498 (neg2 b35) (neg2 b45) (neg2 b49)
  have b69 : v 69 := u5x3 (d3350 v h) b31 b34 (neg2 b88) b63
  have b65 : v 65 := u4x3 h.g5.c973 b31 b63 b34
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b19 : v 19 := u5x1 (d2216 v h) (neg2 b65) (neg2 b64) (neg2 b30) (neg2 b29)
  have b54 : ¬ v 54 := u8x0 (d2852 v h) (neg2 b19) b78 (neg2 b35) b66 (neg2 b18) (neg2 b92) (neg2 b33)
  have b79 : v 79 := u4x2 (d1672 v h) b50 b54 b60
  have b56 : v 56 := u4x3 h.g6.c1257 b50 b54 b60
  have b52 : v 52 := u3x2 h.g7.c1411 (neg2 b88) (neg2 b79)
  exact u4x4 h.g3.c582 (neg2 b45) (neg2 b49) (neg2 b52) (neg2 b56)

theorem d3863 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 66 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b47 : ¬ v 47 := u4x2 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b49)
  have b48 : v 48 := u4x0 (d3860 v h) b63 (neg2 b33) (neg2 b92)
  have b8 : v 8 := u4x0 (d3845 v h) b63 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b89 : ¬ v 89 := u7x0 (d3861 v h) (neg2 b62) b66 b47 b63 (neg2 b33) (neg2 b92)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b45 : ¬ v 45 := u7x0 (d3862 v h) (neg2 b88) b66 (neg2 b49) b63 (neg2 b33) (neg2 b92)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b43 : v 43 := u4x0 (d2033 v h) b60 b76 b47
  have b6 : v 6 := u4x2 (d3267 v h) (neg2 b43) (neg2 b49) (neg2 b48)
  have b11 : v 11 := u4x1 (d1740 v h) (neg2 b62) (neg2 b8) (neg2 b6)
  have b5 : ¬ v 5 := u4x0 h.g0.c12 (neg2 b7) (neg2 b6) (neg2 b8)
  have b44 : ¬ v 44 := u3x0 (d1793 v h) (neg2 b11) (neg2 b48)
  have b75 : v 75 := u9x7 (d1565 v h) (neg2 b6) (neg2 b11) b63 b5 (neg2 b7) (neg2 b8) b60 (neg2 b92)
  exact u2x2 (d1883 v h) (neg2 b75) b44

theorem d3864 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 66 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b48 : v 48 := u4x0 (d3860 v h) b63 (neg2 b33) (neg2 b92)
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b47 : ¬ v 47 := u4x2 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b49)
  have b62 : ¬ v 62 := u6x0 (d3863 v h) b66 (neg2 b49) b63 (neg2 b33) (neg2 b92)
  have b43 : v 43 := u4x0 h.g6.c1147 b47 b60 b62
  have b6 : v 6 := u4x2 (d3267 v h) (neg2 b43) (neg2 b49) (neg2 b48)
  have b8 : v 8 := u4x0 (d3845 v h) b63 (neg2 b33) (neg2 b92)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b74 : ¬ v 74 := u5x0 (d1946 v h) (neg2 b92) (neg2 b89) (neg2 b8) (neg2 b6)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b72 : v 72 := u12x0 (d3125 v h) (neg2 b35) (neg2 b43) (neg2 b49) b74 (neg2 b6) b66 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8)
  have b39 : ¬ v 39 := u4x0 (d3849 v h) (neg2 b18) b62 (neg2 b8)
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b42 : ¬ v 42 := u4x1 h.g3.c531 (neg2 b36) (neg2 b43) (neg2 b49)
  have b41 : ¬ v 41 := u4x1 h.g3.c530 (neg2 b36) (neg2 b43) (neg2 b48)
  exact u4x4 h.g6.c1119 b39 (neg2 b72) b41 b42

theorem d3865 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b47 : ¬ v 47 := u4x2 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b49)
  have b48 : v 48 := u4x0 (d3860 v h) b63 (neg2 b33) (neg2 b92)
  have b8 : v 8 := u4x0 (d3845 v h) b63 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b62 : ¬ v 62 := u6x0 (d3863 v h) b66 (neg2 b49) b63 (neg2 b33) (neg2 b92)
  have b43 : v 43 := u4x0 h.g6.c1147 b47 b60 b62
  have b6 : v 6 := u4x2 (d3267 v h) (neg2 b43) (neg2 b49) (neg2 b48)
  have b46 : ¬ v 46 := u3x1 (d1827 v h) (neg2 b43) (neg2 b8)
  have b45 : ¬ v 45 := u3x0 (d1826 v h) (neg2 b43) (neg2 b6)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b89 : ¬ v 89 := u6x0 (d3864 v h) b66 (neg2 b49) b63 (neg2 b33) (neg2 b92)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b75 : v 75 := u3x0 h.g8.c1447 b76 b77
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b13 : ¬ v 13 := u3x1 (d1794 v h) (neg2 b44) (neg2 b49)
  have b11 : ¬ v 11 := u3x1 (d1793 v h) (neg2 b44) (neg2 b48)
  exact u4x4 (d2561 v h) b13 (neg2 b6) (neg2 b8) b11

theorem d3866 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b48 : v 48 := u4x0 (d3860 v h) b63 (neg2 b33) (neg2 b92)
  have b8 : v 8 := u4x0 (d3845 v h) b63 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b47 : ¬ v 47 := u4x2 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b49)
  have b34 : ¬ v 34 := u4x0 h.g2.c504 (neg2 b35) (neg2 b48) (neg2 b49)
  have b66 : v 66 := u5x0 (d3865 v h) (neg2 b49) b63 (neg2 b33) (neg2 b92)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b89 : ¬ v 89 := u4x0 (d3811 v h) (neg2 b66) b47 (neg2 b68)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b31 : v 31 := u5x0 (d3350 v h) b34 (neg2 b88) b69 b63
  have b45 : ¬ v 45 := u4x2 h.g2.c498 (neg2 b31) (neg2 b35) (neg2 b49)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b43 : v 43 := u4x0 (d2033 v h) b60 b76 b47
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b46 : ¬ v 46 := u3x1 (d1827 v h) (neg2 b43) (neg2 b8)
  exact u3x3 h.g8.c1443 (neg2 b92) (neg2 b77) b46

theorem d3867 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 66 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : ¬ v 49 := u4x0 (d3866 v h) b63 (neg2 b33) (neg2 b92)
  have b8 : v 8 := u4x0 (d3845 v h) b63 (neg2 b33) (neg2 b92)
  have b48 : v 48 := u4x0 (d3860 v h) b63 (neg2 b33) (neg2 b92)
  have b12 : ¬ v 12 := u6x0 (d2452 v h) b49 (neg2 b48) (neg2 b92) b66 (neg2 b8)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b6 : ¬ v 6 := u9x5 (d3748 v h) (neg2 b62) b12 (neg2 b48) b49 b66 b63 (neg2 b33) (neg2 b92)
  have b11 : ¬ v 11 := u6x0 (d3747 v h) (neg2 b7) (neg2 b48) b49 b66 (neg2 b92)
  have b14 : v 14 := u4x3 h.g4.c705 b6 b63 b12
  have b5 : v 5 := u3x1 (d1844 v h) (neg2 b62) b11
  have b32 : ¬ v 32 := u4x2 h.g0.c207 (neg2 b8) (neg2 b14) (neg2 b35)
  have b47 : v 47 := u9x0 (d3287 v h) (neg2 b8) (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b89 : ¬ v 89 := u11x0 (d3288 v h) (neg2 b47) b49 b32 (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : ¬ v 88 := u11x1 (d3289 v h) (neg2 b92) b71 (neg2 b35) b49 (neg2 b8) b66 b6 (neg2 b5) (neg2 b7) (neg2 b48)
  exact u3x3 h.g7.c1395 b87 b88 b89

theorem d3868 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ ¬ v 64 ∨ v 72 ∨ v 78 ∨ ¬ v 44 ∨ ¬ v 43 ∨ v 62 ∨ v 66 ∨ ¬ v 8 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b53 : ¬ v 53 := u5x4 (d1495 v h) (neg2 b18) (neg2 b8) b60 b62
  have b39 : ¬ v 39 := u4x0 (d3849 v h) (neg2 b18) b62 (neg2 b8)
  have b54 : ¬ v 54 := u8x0 (d2852 v h) (neg2 b19) b78 (neg2 b35) b66 (neg2 b18) (neg2 b92) (neg2 b33)
  have b56 : v 56 := u5x1 (d2415 v h) b53 b78 b66 (neg2 b92)
  have b42 : v 42 := u5x1 (d2396 v h) b39 b66 b72 (neg2 b92)
  have b50 : v 50 := u4x0 h.g6.c1255 b54 b60 b62
  have b40 : ¬ v 40 := u4x2 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b42)
  have b36 : ¬ v 36 := u4x0 h.g3.c552 (neg2 b42) (neg2 b50) (neg2 b56)
  exact u4x4 h.g5.c1039 b36 b40 b60 b62

theorem d3869 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 66 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b62 : ¬ v 62 := u5x0 (d3867 v h) b66 b63 (neg2 b33) (neg2 b92)
  have b49 : ¬ v 49 := u4x0 (d3866 v h) b63 (neg2 b33) (neg2 b92)
  have b8 : v 8 := u4x0 (d3845 v h) b63 (neg2 b33) (neg2 b92)
  have b48 : v 48 := u4x0 (d3860 v h) b63 (neg2 b33) (neg2 b92)
  have b12 : ¬ v 12 := u6x0 (d2452 v h) b49 (neg2 b48) (neg2 b92) b66 (neg2 b8)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b46 : ¬ v 46 := u3x1 (d1827 v h) (neg2 b43) (neg2 b8)
  have b75 : v 75 := u5x1 (d3320 v h) b46 (neg2 b92) b49 b66
  have b67 : v 67 := u4x2 h.g6.c1230 b46 b47 b49
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b64 : v 64 := u3x0 (d2560 v h) (neg2 b48) (neg2 b75)
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  have b11 : ¬ v 11 := u3x1 (d1793 v h) (neg2 b44) (neg2 b48)
  have b31 : ¬ v 31 := u4x2 h.g1.c391 (neg2 b24) (neg2 b26) (neg2 b33)
  have b65 : ¬ v 65 := u11x0 (d3868 v h) (neg2 b64) b72 b78 (neg2 b44) (neg2 b43) b62 b66 (neg2 b8) (neg2 b33) (neg2 b92)
  have b89 : ¬ v 89 := u2x0 h.g7.c1412 b65
  have b6 : v 6 := u3x2 (d1861 v h) b12 b65
  have b34 : v 34 := u4x2 h.g5.c973 b31 b63 b65
  have b5 : v 5 := u3x0 (d1843 v h) b11 b65
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b13 : v 13 := u4x0 (d2561 v h) (neg2 b6) (neg2 b8) b11
  have b32 : v 32 := u7x0 (d2277 v h) (neg2 b92) (neg2 b13) (neg2 b5) (neg2 b88) b69 b66
  exact u11x11 (d2275 v h) b65 b72 (neg2 b8) (neg2 b92) (neg2 b13) (neg2 b5) (neg2 b6) (neg2 b34) (neg2 b32) b66 b63

theorem d3870 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ v 66 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u5x0 (d3869 v h) b66 b63 (neg2 b33) (neg2 b92)
  have b62 : ¬ v 62 := u5x0 (d3867 v h) b66 b63 (neg2 b33) (neg2 b92)
  have b49 : ¬ v 49 := u4x0 (d3866 v h) b63 (neg2 b33) (neg2 b92)
  have b48 : v 48 := u4x0 (d3860 v h) b63 (neg2 b33) (neg2 b92)
  have b8 : v 8 := u4x0 (d3845 v h) b63 (neg2 b33) (neg2 b92)
  have b46 : ¬ v 46 := u5x2 (d3795 v h) (neg2 b65) (neg2 b8) (neg2 b47) (neg2 b92)
  have b75 : v 75 := u5x1 (d3320 v h) b46 (neg2 b92) b49 b66
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b64 : v 64 := u3x0 (d2560 v h) (neg2 b48) (neg2 b75)
  exact u11x11 (d3868 v h) (neg2 b65) (neg2 b64) b72 b78 (neg2 b44) (neg2 b43) b62 b66 (neg2 b8) (neg2 b33) (neg2 b92)

theorem d3871 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b49 : ¬ v 49 := u4x0 (d3866 v h) b63 (neg2 b33) (neg2 b92)
  have b48 : v 48 := u4x0 (d3860 v h) b63 (neg2 b33) (neg2 b92)
  have b8 : v 8 := u4x0 (d3845 v h) b63 (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b12 : ¬ v 12 := u6x0 (d2452 v h) b49 (neg2 b48) (neg2 b92) b66 (neg2 b8)
  have b62 : ¬ v 62 := u5x0 (d3867 v h) b66 b63 (neg2 b33) (neg2 b92)
  have b47 : v 47 := u5x0 (d3869 v h) b66 b63 (neg2 b33) (neg2 b92)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b65 : ¬ v 65 := u5x0 (d3870 v h) b66 b63 (neg2 b33) (neg2 b92)
  have b89 : ¬ v 89 := u2x0 h.g7.c1412 b65
  have b6 : v 6 := u3x2 (d1861 v h) b12 b65
  have b31 : v 31 := u4x0 h.g5.c973 b63 b34 b65
  have b53 : ¬ v 53 := u6x2 (d2456 v h) b65 b66 (neg2 b8) b62 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b24 : ¬ v 24 := u8x0 (d3754 v h) b29 b34 b62 (neg2 b6) (neg2 b88) b63 (neg2 b68)
  have b67 : ¬ v 67 := u4x2 h.g4.c890 b24 b63 (neg2 b68)
  have b27 : v 27 := u4x2 h.g4.c893 b24 b63 (neg2 b68)
  have b56 : v 56 := u4x3 h.g7.c1320 b53 b66 b67
  have b26 : ¬ v 26 := u4x0 h.g2.c439 (neg2 b27) (neg2 b47) (neg2 b48)
  have b54 : ¬ v 54 := u4x2 h.g3.c524 (neg2 b33) (neg2 b35) (neg2 b56)
  have b52 : ¬ v 52 := u4x2 h.g2.c519 (neg2 b31) (neg2 b35) (neg2 b56)
  have b22 : v 22 := u4x0 h.g4.c851 b26 b60 (neg2 b68)
  have b50 : v 50 := u4x0 h.g6.c1255 b54 b60 b62
  have b55 : v 55 := u4x2 h.g7.c1297 b52 b63 b65
  exact u4x4 h.g2.c446 (neg2 b22) (neg2 b27) (neg2 b50) (neg2 b55)

theorem d3872 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b48 : v 48 := u4x0 (d3860 v h) b63 (neg2 b33) (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b49 : ¬ v 49 := u4x0 (d3866 v h) b63 (neg2 b33) (neg2 b92)
  have b66 : v 66 := u4x0 (d3871 v h) b63 (neg2 b33) (neg2 b92)
  have b47 : v 47 := u6x0 (d3843 v h) (neg2 b66) (neg2 b48) b49 b87 (neg2 b68)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b8 : v 8 := u4x0 (d3845 v h) b63 (neg2 b33) (neg2 b92)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b89 : ¬ v 89 := u4x0 (d3819 v h) (neg2 b23) (neg2 b62) (neg2 b68)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b31 : v 31 := u5x0 (d3350 v h) b34 (neg2 b88) b69 b63
  have b45 : ¬ v 45 := u4x2 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b47)
  have b76 : ¬ v 76 := u4x2 h.g6.c1188 b45 b63 b49
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b46 : v 46 := u3x2 h.g8.c1443 (neg2 b92) (neg2 b77)
  have b12 : ¬ v 12 := u4x1 h.g1.c248 (neg2 b8) (neg2 b46) (neg2 b48)
  have b65 : ¬ v 65 := u5x0 (d3795 v h) (neg2 b8) (neg2 b46) (neg2 b47) (neg2 b92)
  have b11 : ¬ v 11 := u4x1 h.g0.c122 (neg2 b7) (neg2 b46) (neg2 b48)
  have b6 : v 6 := u3x2 (d1861 v h) b12 b65
  exact u4x4 (d1740 v h) (neg2 b62) b11 (neg2 b8) (neg2 b6)

theorem d3873 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b8 : v 8 := u4x0 (d3845 v h) b63 (neg2 b33) (neg2 b92)
  have b48 : v 48 := u4x0 (d3860 v h) b63 (neg2 b33) (neg2 b92)
  have b49 : ¬ v 49 := u4x0 (d3866 v h) b63 (neg2 b33) (neg2 b92)
  have b66 : v 66 := u4x0 (d3871 v h) b63 (neg2 b33) (neg2 b92)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b47 : v 47 := u6x0 (d3843 v h) (neg2 b66) (neg2 b48) b49 b87 (neg2 b68)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b62 : ¬ v 62 := u4x0 (d3872 v h) b63 (neg2 b33) (neg2 b92)
  have b89 : ¬ v 89 := u9x0 (d3859 v h) (neg2 b47) b62 b49 (neg2 b66) b63 (neg2 b35) (neg2 b33) (neg2 b68)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b54 : ¬ v 54 := u7x1 (d3404 v h) (neg2 b33) (neg2 b47) (neg2 b88) (neg2 b66) b63 (neg2 b48)
  have b31 : v 31 := u5x0 (d3350 v h) b34 (neg2 b88) b69 b63
  have b50 : v 50 := u4x0 h.g6.c1255 b54 b60 b62
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b52 : v 52 := u3x2 h.g7.c1411 (neg2 b88) (neg2 b79)
  have b56 : v 56 := u4x3 h.g7.c1341 b53 b54 (neg2 b79)
  exact u4x4 h.g2.c519 (neg2 b31) (neg2 b35) (neg2 b52) (neg2 b56)

theorem d3874 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 48 ∨ v 47 ∨ ¬ v 49 ∨ ¬ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b7 : ¬ v 7 := u7x1 (d3764 v h) b8 b48 (neg2 b49) (neg2 b63) b47 (neg2 b92)
  have b62 : v 62 := u6x4 (d3057 v h) b47 (neg2 b16) (neg2 b15) b61 b48
  exact u3x3 h.g8.c1438 (neg2 b92) (neg2 b62) b7

theorem d3875 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 49 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b47 : ¬ v 47 := u4x2 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b49)
  have b63 : v 63 := u3x0 (d3873 v h) (neg2 b33) (neg2 b92)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b8 : v 8 := u6x0 (d3874 v h) b48 b47 (neg2 b49) (neg2 b63) (neg2 b92)
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b89 : ¬ v 89 := u2x0 h.g7.c1412 b65
  have b45 : v 45 := u4x0 h.g6.c1207 b47 b48 b65
  have b32 : ¬ v 32 := u7x1 (d3768 v h) (neg2 b49) (neg2 b63) b47 b89 (neg2 b33) (neg2 b92)
  have b31 : ¬ v 31 := u4x0 h.g2.c498 (neg2 b35) (neg2 b45) (neg2 b49)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b88 : ¬ v 88 := u3x0 h.g7.c1408 (neg2 b70) b31
  have b87 : v 87 := u3x0 h.g7.c1395 b88 b89
  have b5 : v 5 := u2x1 (d1885 v h) (neg2 b87)
  have b6 : v 6 := u2x1 (d1886 v h) (neg2 b87)
  have b62 : v 62 := u5x3 (d3229 v h) b47 (neg2 b6) b65 b48
  have b7 : ¬ v 7 := u4x1 h.g0.c12 (neg2 b5) (neg2 b6) (neg2 b8)
  exact u3x3 h.g8.c1438 (neg2 b92) (neg2 b62) b7

theorem d3876 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 48 ∨ v 47 ∨ ¬ v 49 ∨ ¬ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  have b62 : v 62 := u4x3 h.g6.c1147 b43 b47 b60
  have b44 : v 44 := u4x0 h.g6.c1177 b47 (neg2 b76) b61
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b20 : ¬ v 20 := u4x1 h.g1.c346 (neg2 b16) (neg2 b44) (neg2 b48)
  have b21 : ¬ v 21 := u4x1 h.g1.c347 (neg2 b16) (neg2 b44) (neg2 b49)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  exact u4x4 h.g4.c822 b18 (neg2 b63) b20 b21

theorem d3877 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 49 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b63 : v 63 := u3x0 (d3873 v h) (neg2 b33) (neg2 b92)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b47 : ¬ v 47 := u4x2 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b49)
  have b48 : v 48 := u4x0 (d3875 v h) (neg2 b49) (neg2 b33) (neg2 b92)
  have b8 : v 8 := u6x0 (d3876 v h) (neg2 b48) b47 (neg2 b49) (neg2 b63) (neg2 b92)
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b89 : ¬ v 89 := u2x0 h.g7.c1412 b65
  have b32 : ¬ v 32 := u7x1 (d3768 v h) (neg2 b49) (neg2 b63) b47 b89 (neg2 b33) (neg2 b92)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b5 : ¬ v 5 := u6x1 (d3529 v h) (neg2 b33) b89 (neg2 b63) (neg2 b7) (neg2 b48)
  have b87 : ¬ v 87 := u2x0 (d1885 v h) b5
  have b64 : v 64 := u3x2 (d1838 v h) b5 (neg2 b62)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b21 : v 21 := u4x3 h.g4.c819 b18 (neg2 b63) (neg2 b64)
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b43 : ¬ v 43 := u4x2 h.g1.c342 (neg2 b15) (neg2 b21) (neg2 b49)
  have b45 : ¬ v 45 := u4x2 h.g2.c498 (neg2 b31) (neg2 b35) (neg2 b49)
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  exact u3x3 h.g7.c1410 (neg2 b88) (neg2 b76) b45

theorem d3878 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b63 : v 63 := u3x0 (d3873 v h) (neg2 b33) (neg2 b92)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b47 : ¬ v 47 := u4x2 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b49)
  have b48 : v 48 := u4x0 (d3875 v h) (neg2 b49) (neg2 b33) (neg2 b92)
  have b8 : v 8 := u6x0 (d3876 v h) (neg2 b48) b47 (neg2 b49) (neg2 b63) (neg2 b92)
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b62 : ¬ v 62 := u4x0 (d3877 v h) (neg2 b49) (neg2 b33) (neg2 b92)
  have b43 : v 43 := u4x0 h.g6.c1147 b47 b60 b62
  have b21 : ¬ v 21 := u4x1 h.g1.c342 (neg2 b15) (neg2 b43) (neg2 b49)
  have b20 : ¬ v 20 := u4x1 h.g1.c341 (neg2 b15) (neg2 b43) (neg2 b48)
  exact u4x4 h.g4.c813 b18 b66 b20 b21

theorem d3879 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 47 ∨ ¬ v 62 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b63 : v 63 := u3x0 (d3873 v h) (neg2 b33) (neg2 b92)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b49 : ¬ v 49 := u3x0 (d3878 v h) (neg2 b33) (neg2 b92)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b54 : ¬ v 54 := u8x0 (d3064 v h) (neg2 b35) (neg2 b46) (neg2 b33) b78 (neg2 b47) b66 (neg2 b92)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b5 : ¬ v 5 := u7x5 (d2948 v h) (neg2 b92) (neg2 b46) (neg2 b63) (neg2 b47) (neg2 b7) b8
  have b64 : v 64 := u3x2 (d1838 v h) b5 (neg2 b62)
  have b21 : v 21 := u4x3 h.g4.c819 b18 (neg2 b63) (neg2 b64)
  have b19 : ¬ v 19 := u4x0 h.g1.c314 (neg2 b21) (neg2 b33) (neg2 b35)
  have b14 : ¬ v 14 := u3x1 (d1806 v h) (neg2 b21) (neg2 b15)
  have b50 : v 50 := u8x2 (d1584 v h) b54 b60 b65 b61 b18 b19 (neg2 b16)
  have b59 : ¬ v 59 := u3x0 (d1869 v h) b14 b8
  have b51 : ¬ v 51 := u3x2 (d2263 v h) (neg2 b63) (neg2 b50)
  have b56 : ¬ v 56 := u4x3 h.g1.c363 (neg2 b15) (neg2 b21) (neg2 b50)
  exact u4x4 h.g7.c1284 b51 b54 b59 b56

theorem d3880 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 8 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b5 : v 5 := u2x1 (d1885 v h) (neg2 b87)
  have b6 : v 6 := u2x1 (d1886 v h) (neg2 b87)
  exact u4x4 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d3881 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 14 ∨ ¬ v 8 ∨ ¬ v 7 ∨ ¬ v 62 ∨ v 48 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u6x0 (d3225 v h) b6 (neg2 b7) (neg2 b63) (neg2 b8) b48
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  exact u4x4 h.g0.c17 (neg2 b7) (neg2 b11) (neg2 b8) (neg2 b12)

theorem d3882 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 64 ∨ ¬ v 8 ∨ v 18 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  exact u6x6 (d1950 v h) (neg2 b64) b18 b53 (neg2 b63) b90 (neg2 b50)

theorem d3883 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 48 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b63 : v 63 := u3x0 (d3873 v h) (neg2 b33) (neg2 b92)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b49 : ¬ v 49 := u3x0 (d3878 v h) (neg2 b33) (neg2 b92)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b47 : v 47 := u4x0 (d3817 v h) (neg2 b7) b48 b49
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b32 : ¬ v 32 := u4x0 h.g2.c499 (neg2 b33) (neg2 b46) (neg2 b47)
  have b54 : ¬ v 54 := u8x0 (d3064 v h) (neg2 b35) (neg2 b46) (neg2 b33) b78 (neg2 b47) b66 (neg2 b92)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b89 : ¬ v 89 := u2x0 h.g7.c1412 b65
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b8 : v 8 := u5x0 (d3879 v h) (neg2 b47) (neg2 b62) (neg2 b33) (neg2 b92)
  have b87 : ¬ v 87 := u3x0 (d3880 v h) (neg2 b8) (neg2 b7)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b50 : ¬ v 50 := u5x0 (d3882 v h) (neg2 b64) (neg2 b8) b18 (neg2 b63)
  have b79 : v 79 := u4x2 (d1672 v h) b50 b54 b60
  have b56 : v 56 := u4x3 h.g6.c1257 b50 b54 b60
  have b52 : v 52 := u3x2 h.g7.c1411 (neg2 b88) (neg2 b79)
  exact u4x4 h.g2.c519 (neg2 b31) (neg2 b35) (neg2 b52) (neg2 b56)

theorem d3884 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 48 ∨ v 49 ∨ ¬ v 16 ∨ ¬ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b44 : v 44 := u4x0 h.g6.c1182 b47 b48 b49
  exact u4x4 h.g1.c337 (neg2 b15) (neg2 b16) (neg2 b43) (neg2 b44)

theorem d3885 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 37 ∨ v 51 ∨ ¬ v 36 ∨ ¬ v 50 ∨ v 40 ∨ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b55 : v 55 := u4x2 h.g7.c1288 b51 b54 b61
  have b41 : v 41 := u4x2 h.g5.c1072 b37 b40 b61
  exact u4x4 h.g3.c551 (neg2 b36) (neg2 b41) (neg2 b50) (neg2 b55)

theorem d3886 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b63 : v 63 := u3x0 (d3873 v h) (neg2 b33) (neg2 b92)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b49 : ¬ v 49 := u3x0 (d3878 v h) (neg2 b33) (neg2 b92)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b62 : ¬ v 62 := u4x0 (d3883 v h) b48 (neg2 b33) (neg2 b92)
  have b47 : v 47 := u5x0 (d3884 v h) b48 b49 (neg2 b16) (neg2 b15)
  have b54 : ¬ v 54 := u8x0 (d3064 v h) (neg2 b35) (neg2 b46) (neg2 b33) b78 (neg2 b47) b66 (neg2 b92)
  have b40 : ¬ v 40 := u6x2 (d3231 v h) (neg2 b33) (neg2 b47) (neg2 b92) (neg2 b63) b48
  have b50 : v 50 := u4x0 h.g6.c1255 b54 b60 b62
  have b36 : v 36 := u4x0 h.g5.c1039 b40 b60 b62
  have b51 : ¬ v 51 := u3x2 (d2263 v h) (neg2 b63) (neg2 b50)
  have b37 : ¬ v 37 := u3x1 (d1572 v h) (neg2 b63) (neg2 b36)
  have b61 : v 61 := u7x0 (d3885 v h) b37 b51 (neg2 b36) (neg2 b50) b40 b54
  have b8 : v 8 := u3x2 h.g8.c1439 (neg2 b92) (neg2 b61)
  have b53 : ¬ v 53 := u5x4 (d1496 v h) (neg2 b46) (neg2 b8) b60 b62
  have b39 : ¬ v 39 := u3x1 (d1821 v h) (neg2 b36) (neg2 b8)
  have b56 : v 56 := u5x1 (d2415 v h) b53 b78 b66 (neg2 b92)
  have b42 : v 42 := u5x1 (d2396 v h) b39 b66 b72 (neg2 b92)
  exact u4x4 h.g3.c552 (neg2 b36) (neg2 b42) (neg2 b50) (neg2 b56)

theorem d3887 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 48 ∨ ¬ v 46 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b8 : ¬ v 8 := u3x2 (d1827 v h) (neg2 b43) (neg2 b46)
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b18 : ¬ v 18 := u4x1 h.g1.c339 (neg2 b15) (neg2 b43) (neg2 b46)
  have b20 : ¬ v 20 := u4x1 h.g1.c341 (neg2 b15) (neg2 b43) (neg2 b48)
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b21 : v 21 := u4x3 h.g4.c822 b18 (neg2 b63) b20
  exact u3x3 (d1806 v h) (neg2 b21) (neg2 b14) (neg2 b15)

theorem d3888 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b63 : v 63 := u3x0 (d3873 v h) (neg2 b33) (neg2 b92)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b49 : ¬ v 49 := u3x0 (d3878 v h) (neg2 b33) (neg2 b92)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b48 : v 48 := u3x0 (d3886 v h) (neg2 b33) (neg2 b92)
  have b43 : ¬ v 43 := u4x0 (d3887 v h) (neg2 b48) (neg2 b46) (neg2 b63)
  have b47 : v 47 := u4x1 h.g6.c1149 b43 b60 b49
  have b54 : ¬ v 54 := u8x0 (d3064 v h) (neg2 b35) (neg2 b46) (neg2 b33) b78 (neg2 b47) b66 (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b62 : ¬ v 62 := u5x2 (d3879 v h) b8 (neg2 b47) (neg2 b33) (neg2 b92)
  have b80 : v 80 := u6x0 (d3059 v h) b54 b78 (neg2 b63) b61 b62
  have b50 : v 50 := u4x0 h.g6.c1255 b54 b60 b62
  have b53 : v 53 := u3x2 h.g8.c1444 (neg2 b92) (neg2 b80)
  have b51 : ¬ v 51 := u3x2 (d2263 v h) (neg2 b63) (neg2 b50)
  have b55 : ¬ v 55 := u4x3 h.g3.c584 (neg2 b46) (neg2 b48) (neg2 b53)
  exact u4x4 h.g7.c1288 b51 b54 b55 b61

theorem d3889 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b63 : v 63 := u3x0 (d3873 v h) (neg2 b33) (neg2 b92)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b48 : v 48 := u3x0 (d3886 v h) (neg2 b33) (neg2 b92)
  have b49 : ¬ v 49 := u3x0 (d3878 v h) (neg2 b33) (neg2 b92)
  have b8 : v 8 := u3x0 (d3888 v h) (neg2 b33) (neg2 b92)
  have b12 : ¬ v 12 := u6x0 (d2452 v h) b49 (neg2 b48) (neg2 b92) b66 (neg2 b8)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b43 : ¬ v 43 := u4x0 (d3887 v h) (neg2 b48) (neg2 b46) (neg2 b63)
  have b47 : v 47 := u4x1 h.g6.c1149 b43 b60 b49
  have b65 : ¬ v 65 := u5x0 (d3795 v h) (neg2 b8) (neg2 b46) (neg2 b47) (neg2 b92)
  have b6 : v 6 := u3x2 (d1861 v h) b12 b65
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b11 : v 11 := u4x1 (d1740 v h) (neg2 b62) (neg2 b8) (neg2 b6)
  exact u6x6 (d3747 v h) (neg2 b11) (neg2 b7) (neg2 b48) b49 b66 (neg2 b92)

theorem d3890 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b35 : v 35 := u3x0 (d3806 v h) (neg2 b33) (neg2 b92)
  have b63 : v 63 := u3x0 (d3873 v h) (neg2 b33) (neg2 b92)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b49 : ¬ v 49 := u3x0 (d3878 v h) (neg2 b33) (neg2 b92)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b48 : v 48 := u3x0 (d3886 v h) (neg2 b33) (neg2 b92)
  have b43 : ¬ v 43 := u4x0 (d3887 v h) (neg2 b48) (neg2 b46) (neg2 b63)
  have b47 : v 47 := u4x1 h.g6.c1149 b43 b60 b49
  have b54 : ¬ v 54 := u8x0 (d3064 v h) (neg2 b35) (neg2 b46) (neg2 b33) b78 (neg2 b47) b66 (neg2 b92)
  have b8 : v 8 := u3x0 (d3888 v h) (neg2 b33) (neg2 b92)
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b65 : ¬ v 65 := u5x0 (d3795 v h) (neg2 b8) (neg2 b46) (neg2 b47) (neg2 b92)
  have b12 : ¬ v 12 := u6x0 (d2452 v h) b49 (neg2 b48) (neg2 b92) b66 (neg2 b8)
  have b6 : v 6 := u3x2 (d1861 v h) b12 b65
  have b62 : ¬ v 62 := u3x0 (d3889 v h) (neg2 b33) (neg2 b92)
  have b50 : v 50 := u4x0 h.g6.c1255 b54 b60 b62
  have b64 : ¬ v 64 := u5x1 (d3882 v h) (neg2 b50) (neg2 b8) b18 (neg2 b63)
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  exact u4x4 h.g7.c1309 b52 b54 b64 b65

theorem d3891 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 66 ∨ ¬ v 62 ∨ v 47 ∨ v 8 ∨ ¬ v 49 ∨ v 63 ∨ v 48 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b29 : v 29 := u4x0 h.g5.c933 b33 b60 b35
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b34 : v 34 := u4x2 h.g5.c993 b31 b33 b35
  have b5 : ¬ v 5 := u10x7 (d2878 v h) b66 b33 (neg2 b49) b31 b63 b47 (neg2 b7) b8 b48
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  have b32 : v 32 := u7x0 (d3738 v h) b5 b66 (neg2 b44) b47 b35 (neg2 b92)
  exact u4x4 h.g0.c80 (neg2 b7) (neg2 b11) (neg2 b32) (neg2 b34)

theorem d3892 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 44 ∨ v 61 ∨ v 8 ∨ ¬ v 49 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b30 : ¬ v 30 := u4x0 h.g2.c494 (neg2 b35) (neg2 b44) (neg2 b49)
  have b70 : ¬ v 70 := u4x2 h.g5.c961 b30 b33 b61
  have b59 : v 59 := u4x2 h.g5.c958 b30 b33 b61
  have b29 : v 29 := u4x0 (d1680 v h) b33 b70 b60
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  exact u3x3 (d1818 v h) (neg2 b14) (neg2 b35) (neg2 b29)

theorem d3893 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 8 ∨ ¬ v 49 ∨ v 63 ∨ v 48 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  have b35 : ¬ v 35 := u6x0 (d3892 v h) (neg2 b44) b61 b8 (neg2 b49) b33
  have b29 : v 29 := u4x0 h.g5.c933 b33 b60 b35
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b34 : v 34 := u4x2 h.g5.c993 b31 b33 b35
  have b62 : ¬ v 62 := u9x2 (d3891 v h) b35 b66 b47 b8 (neg2 b49) b63 b48 (neg2 b92)
  have b12 : ¬ v 12 := u3x1 (d1817 v h) (neg2 b34) (neg2 b29)
  have b43 : v 43 := u4x0 h.g6.c1147 b47 b60 b62
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  exact u3x3 (d1830 v h) (neg2 b43) (neg2 b49) (neg2 b14)

theorem d3894 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 66 ∨ ¬ v 11 ∨ ¬ v 7 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b29 : v 29 := u4x0 h.g5.c933 b33 b60 b35
  have b32 : v 32 := u5x0 (d3770 v h) (neg2 b11) b66 b35 (neg2 b92)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b34 : ¬ v 34 := u4x3 h.g0.c80 (neg2 b7) (neg2 b11) (neg2 b32)
  exact u4x4 h.g5.c993 b31 b33 b34 b35

theorem d3895 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 62 ∨ v 8 ∨ ¬ v 49 ∨ v 63 ∨ v 48 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b47 : v 47 := u6x0 (d3893 v h) b8 (neg2 b49) b63 b48 (neg2 b92)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b5 : ¬ v 5 := u8x5 (d2908 v h) (neg2 b92) (neg2 b49) b63 (neg2 b47) (neg2 b7) b8 b48
  have b89 : ¬ v 89 := u3x0 h.g7.c1413 (neg2 b62) b5
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  have b64 : v 64 := u3x2 (d1838 v h) b5 (neg2 b62)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b35 : v 35 := u5x0 (d3894 v h) b66 (neg2 b11) (neg2 b7) (neg2 b92)
  have b44 : ¬ v 44 := u6x1 (d3892 v h) (neg2 b35) b61 b8 (neg2 b49) b33
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b45 : v 45 := u5x0 (d2903 v h) b75 (neg2 b88) b63 b48
  have b31 : ¬ v 31 := u4x0 h.g2.c498 (neg2 b35) (neg2 b45) (neg2 b49)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b29 : v 29 := u4x0 (d1680 v h) b33 b70 b60
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b59 : ¬ v 59 := u3x0 (d1869 v h) b14 b8
  have b53 : v 53 := u7x0 (d2417 v h) b78 b66 (neg2 b88) (neg2 b49) (neg2 b45) (neg2 b92)
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b30 : v 30 := u4x0 (d2290 v h) b33 b70 b59
  have b51 : ¬ v 51 := u3x0 (d1797 v h) (neg2 b7) (neg2 b53)
  have b55 : ¬ v 55 := u4x3 h.g0.c143 (neg2 b7) (neg2 b11) (neg2 b53)
  have b65 : v 65 := u4x3 h.g5.c991 b31 b33 b34
  have b19 : v 19 := u5x1 (d2216 v h) (neg2 b65) (neg2 b64) (neg2 b30) (neg2 b29)
  have b56 : ¬ v 56 := u7x0 (d2897 v h) b59 (neg2 b30) (neg2 b35) b61 (neg2 b49) (neg2 b47)
  have b54 : v 54 := u4x1 h.g6.c1282 b51 b59 b61
  exact u7x7 (d1905 v h) b66 (neg2 b19) (neg2 b64) b56 (neg2 b65) b55 (neg2 b54)

theorem d3896 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 8 ∨ ¬ v 49 ∨ v 63 ∨ v 48 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b47 : v 47 := u6x0 (d3893 v h) b8 (neg2 b49) b63 b48 (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b5 : ¬ v 5 := u8x5 (d2908 v h) (neg2 b92) (neg2 b49) b63 (neg2 b47) (neg2 b7) b8 b48
  have b89 : ¬ v 89 := u3x0 h.g7.c1413 (neg2 b62) b5
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b66 : v 66 := u7x0 (d3895 v h) (neg2 b62) b8 (neg2 b49) b63 b48 (neg2 b92)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b45 : v 45 := u5x0 (d2903 v h) b75 (neg2 b88) b63 b48
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  exact u4x4 h.g2.c498 (neg2 b31) (neg2 b35) (neg2 b45) (neg2 b49)

theorem d3898 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 35 ∨ ¬ v 53 ∨ ¬ v 54 ∨ v 31 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b19 : v 19 := u6x1 (d3037 v h) b35 b31 (neg2 b89) (neg2 b65) b63
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  exact u4x4 h.g1.c373 (neg2 b18) (neg2 b19) (neg2 b53) (neg2 b54)

theorem d3899 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 8 ∨ ¬ v 49 ∨ v 63 ∨ v 48 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b62 : ¬ v 62 := u6x0 (d3896 v h) b8 (neg2 b49) b63 b48 (neg2 b92)
  have b29 : v 29 := u4x0 h.g5.c931 b33 b60 b62
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b47 : v 47 := u6x0 (d3893 v h) b8 (neg2 b49) b63 b48 (neg2 b92)
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  have b56 : ¬ v 56 := u4x3 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b54)
  have b53 : v 53 := u5x0 (d2415 v h) b56 b78 b66 (neg2 b92)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b34 : v 34 := u4x2 h.g5.c993 b31 b33 b35
  have b64 : v 64 := u4x2 h.g5.c969 b31 b63 b35
  have b12 : ¬ v 12 := u3x1 (d1817 v h) (neg2 b34) (neg2 b29)
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b89 : ¬ v 89 := u7x0 (d3898 v h) b35 (neg2 b53) (neg2 b54) b31 b63 (neg2 b92)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b6 : ¬ v 6 := u6x2 (d3780 v h) (neg2 b14) b48 (neg2 b49) (neg2 b88) b63
  have b30 : v 30 := u5x1 (d3140 v h) b31 b6 b61 b33
  have b65 : v 65 := u3x1 (d1861 v h) b12 b6
  have b19 : v 19 := u5x1 (d2216 v h) (neg2 b65) (neg2 b64) (neg2 b30) (neg2 b29)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  exact u4x4 h.g1.c373 (neg2 b18) (neg2 b19) (neg2 b53) (neg2 b54)

theorem d3900 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 49 ∨ v 63 ∨ v 48 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b47 : v 47 := u6x0 (d3893 v h) b8 (neg2 b49) b63 b48 (neg2 b92)
  have b62 : ¬ v 62 := u6x0 (d3896 v h) b8 (neg2 b49) b63 b48 (neg2 b92)
  have b29 : v 29 := u4x0 h.g5.c931 b33 b60 b62
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  have b56 : ¬ v 56 := u4x3 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b54)
  have b53 : v 53 := u5x0 (d2415 v h) b56 b78 b66 (neg2 b92)
  have b46 : ¬ v 46 := u4x0 h.g3.c583 (neg2 b47) (neg2 b53) (neg2 b54)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b35 : v 35 := u6x0 (d3899 v h) b8 (neg2 b49) b63 b48 (neg2 b92)
  have b44 : ¬ v 44 := u6x1 (d3892 v h) (neg2 b35) b61 b8 (neg2 b49) b33
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b59 : ¬ v 59 := u3x0 (d1869 v h) b14 b8
  have b67 : v 67 := u3x0 (d1866 v h) b14 b8
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b26 : ¬ v 26 := u8x1 (d1577 v h) b63 (neg2 b24) (neg2 b47) b50 b62 b60 (neg2 b76)
  have b22 : v 22 := u4x0 h.g4.c851 b26 b60 (neg2 b68)
  have b23 : v 23 := u4x0 h.g4.c881 b26 (neg2 b67) (neg2 b68)
  exact u4x4 h.g1.c379 (neg2 b22) (neg2 b23) (neg2 b29) (neg2 b30)

theorem d3901 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 62 ∨ v 47 ∨ ¬ v 8 ∨ v 63 ∨ v 48 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b29 : v 29 := u4x0 h.g5.c933 b33 b60 b35
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b11 : ¬ v 11 := u5x2 (d3894 v h) b35 b66 (neg2 b7) (neg2 b92)
  have b12 : ¬ v 12 := u5x2 (d3082 v h) b35 b32 b66 (neg2 b92)
  have b6 : ¬ v 6 := u4x3 (d1740 v h) (neg2 b62) b11 (neg2 b8)
  have b5 : v 5 := u3x1 (d1844 v h) (neg2 b62) b11
  have b14 : v 14 := u3x0 (d1863 v h) b12 b6
  have b89 : ¬ v 89 := u9x3 (d3143 v h) (neg2 b5) (neg2 b7) b66 b33 (neg2 b92) b63 (neg2 b8) b48
  exact u10x10 (d3089 v h) (neg2 b14) b47 b66 b89 (neg2 b7) (neg2 b5) (neg2 b92) b63 (neg2 b8) b48

theorem d3902 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 66 ∨ ¬ v 62 ∨ ¬ v 8 ∨ v 63 ∨ v 48 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  exact u9x9 (d3143 v h) (neg2 b5) (neg2 b7) b66 (neg2 b89) b33 (neg2 b92) b63 (neg2 b8) b48

theorem d3903 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 11 ∨ v 5 ∨ ¬ v 35 ∨ ¬ v 7 ∨ ¬ v 8 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b12 : ¬ v 12 := u4x3 h.g0.c17 (neg2 b7) (neg2 b11) (neg2 b8)
  have b43 : ¬ v 43 := u4x2 h.g2.c489 (neg2 b29) (neg2 b35) (neg2 b49)
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b6 : v 6 := u4x0 h.g4.c705 b63 b12 b14
  exact u9x9 (d1565 v h) (neg2 b6) (neg2 b11) b63 b5 (neg2 b7) (neg2 b8) b60 b75 (neg2 b92)

theorem d3904 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 62 ∨ v 47 ∨ ¬ v 49 ∨ v 63 ∨ v 48 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b8 : v 8 := u5x0 (d3900 v h) (neg2 b49) b63 b48 (neg2 b92)
  have b35 : v 35 := u7x0 (d3901 v h) (neg2 b62) b47 (neg2 b8) b63 b48 (neg2 b92)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b89 : ¬ v 89 := u7x0 (d3902 v h) b66 (neg2 b62) (neg2 b8) b63 b48 (neg2 b92)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b5 : ¬ v 5 := u9x2 (d3169 v h) (neg2 b7) b66 (neg2 b88) b33 (neg2 b92) b63 (neg2 b8) b48
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  have b12 : ¬ v 12 := u4x3 h.g0.c17 (neg2 b7) (neg2 b11) (neg2 b8)
  have b29 : ¬ v 29 := u9x0 (d3903 v h) (neg2 b11) b5 (neg2 b35) (neg2 b7) (neg2 b8) (neg2 b49) b63 (neg2 b92)
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b45 : ¬ v 45 := u4x2 h.g2.c498 (neg2 b31) (neg2 b35) (neg2 b49)
  have b65 : v 65 := u4x3 h.g6.c1189 b45 b63 b48
  have b43 : v 43 := u7x4 (d2412 v h) b48 b45 b89 (neg2 b7) b47 (neg2 b92)
  have b75 : v 75 := u5x1 (d2903 v h) b45 (neg2 b88) b63 b48
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b6 : v 6 := u4x0 h.g4.c705 b63 b12 b14
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b74 : ¬ v 74 := u6x0 (d1546 v h) (neg2 b11) (neg2 b19) (neg2 b18) (neg2 b7) (neg2 b92)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b42 : v 42 := u8x0 (d3122 v h) (neg2 b73) b72 (neg2 b6) b66 (neg2 b92) b63 (neg2 b8)
  have b38 : v 38 := u3x2 h.g7.c1409 (neg2 b88) (neg2 b73)
  exact u4x4 h.g2.c477 (neg2 b31) (neg2 b35) (neg2 b38) (neg2 b42)

theorem d3905 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 47 ∨ ¬ v 49 ∨ v 63 ∨ v 48 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b8 : v 8 := u5x0 (d3900 v h) (neg2 b49) b63 b48 (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b66 : v 66 := u7x0 (d3904 v h) (neg2 b62) b47 (neg2 b49) b63 b48 (neg2 b92)
  have b89 : ¬ v 89 := u4x0 (d3811 v h) (neg2 b66) b47 (neg2 b68)
  have b6 : v 6 := u8x3 (d3735 v h) (neg2 b62) (neg2 b66) (neg2 b49) b63 b47 b89 (neg2 b92)
  have b11 : ¬ v 11 := u5x2 (d1563 v h) (neg2 b66) (neg2 b6) b63 (neg2 b68)
  exact u4x4 (d1740 v h) (neg2 b62) b11 (neg2 b8) (neg2 b6)

theorem d3906 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 49 ∨ v 63 ∨ v 48 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b8 : v 8 := u5x0 (d3900 v h) (neg2 b49) b63 b48 (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b62 : ¬ v 62 := u6x0 (d3905 v h) b47 (neg2 b49) b63 b48 (neg2 b92)
  have b29 : v 29 := u4x0 h.g5.c931 b33 b60 b62
  have b43 : v 43 := u4x0 h.g6.c1147 b47 b60 b62
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b35 : ¬ v 35 := u4x1 h.g2.c489 (neg2 b29) (neg2 b43) (neg2 b49)
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b12 : ¬ v 12 := u6x1 (d2875 v h) (neg2 b29) (neg2 b43) (neg2 b49) b31 b63
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  have b64 : v 64 := u4x2 h.g5.c969 b31 b63 b35
  have b69 : v 69 := u5x2 (d3041 v h) b32 b35 b66 (neg2 b92)
  have b67 : v 67 := u4x2 h.g5.c996 b32 b66 b35
  have b11 : ¬ v 11 := u5x1 (d3770 v h) b32 b66 b35 (neg2 b92)
  have b6 : v 6 := u4x0 h.g4.c705 b63 b12 b14
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b75 : ¬ v 75 := u2x1 (d2864 v h) (neg2 b69)
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b13 : v 13 := u4x0 (d2561 v h) (neg2 b6) (neg2 b8) b11
  have b45 : ¬ v 45 := u6x0 (d3758 v h) (neg2 b49) b12 b11 (neg2 b6) b47
  have b65 : v 65 := u5x2 (d3229 v h) b47 (neg2 b6) b62 b48
  have b19 : v 19 := u5x1 (d2216 v h) (neg2 b65) (neg2 b64) (neg2 b30) (neg2 b29)
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  have b88 : ¬ v 88 := u5x2 (d2903 v h) b45 b75 b63 b48
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b53 : ¬ v 53 := u4x2 h.g1.c373 (neg2 b18) (neg2 b19) (neg2 b54)
  have b26 : v 26 := u4x1 h.g4.c851 b22 b60 (neg2 b68)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b39 : ¬ v 39 := u4x0 (d3849 v h) (neg2 b18) b62 (neg2 b8)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b7 : v 7 := u10x1 (d3164 v h) (neg2 b13) b48 b66 b62 (neg2 b89) b33 (neg2 b92) b63 (neg2 b8)
  have b74 : ¬ v 74 := u5x0 (d1946 v h) (neg2 b92) (neg2 b89) (neg2 b8) (neg2 b6)
  have b42 : v 42 := u5x1 (d2396 v h) b39 b66 b72 (neg2 b92)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b40 : ¬ v 40 := u9x1 (d1560 v h) b50 (neg2 b26) b80 (neg2 b24) b62 (neg2 b42) b63 b60
  have b36 : ¬ v 36 := u4x0 h.g3.c531 (neg2 b42) (neg2 b43) (neg2 b49)
  exact u12x12 (d2401 v h) b40 (neg2 b49) b47 b11 b12 b36 (neg2 b7) b87 (neg2 b73) b75 (neg2 b42) (neg2 b92)

theorem d3907 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 62 ∨ ¬ v 49 ∨ v 63 ∨ v 48 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b8 : v 8 := u5x0 (d3900 v h) (neg2 b49) b63 b48 (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b89 : ¬ v 89 := u7x0 (d3902 v h) b66 (neg2 b62) (neg2 b8) b63 b48 (neg2 b92)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b5 : ¬ v 5 := u9x2 (d3169 v h) (neg2 b7) b66 (neg2 b88) b33 (neg2 b92) b63 (neg2 b8) b48
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  have b12 : ¬ v 12 := u4x3 h.g0.c17 (neg2 b7) (neg2 b11) (neg2 b8)
  have b35 : v 35 := u5x0 (d3894 v h) b66 (neg2 b11) (neg2 b7) (neg2 b92)
  have b29 : ¬ v 29 := u9x0 (d3903 v h) (neg2 b11) b5 (neg2 b35) (neg2 b7) (neg2 b8) (neg2 b49) b63 (neg2 b92)
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b45 : ¬ v 45 := u4x2 h.g2.c498 (neg2 b31) (neg2 b35) (neg2 b49)
  have b65 : v 65 := u4x3 h.g6.c1189 b45 b63 b48
  have b75 : v 75 := u5x1 (d2903 v h) b45 (neg2 b88) b63 b48
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b6 : v 6 := u4x0 h.g4.c705 b63 b12 b14
  have b74 : ¬ v 74 := u6x0 (d1546 v h) (neg2 b11) (neg2 b19) (neg2 b18) (neg2 b7) (neg2 b92)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b42 : v 42 := u8x0 (d3122 v h) (neg2 b73) b72 (neg2 b6) b66 (neg2 b92) b63 (neg2 b8)
  have b38 : v 38 := u3x2 h.g7.c1409 (neg2 b88) (neg2 b73)
  exact u4x4 h.g2.c477 (neg2 b31) (neg2 b35) (neg2 b38) (neg2 b42)

theorem d3908 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 49 ∨ v 63 ∨ v 48 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b66 : v 66 := u6x0 (d3907 v h) (neg2 b62) (neg2 b49) b63 b48 (neg2 b92)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b89 : ¬ v 89 := u4x0 (d3819 v h) (neg2 b23) (neg2 b62) (neg2 b68)
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b45 : v 45 := u5x0 (d2903 v h) b75 (neg2 b88) b63 b48
  exact u4x4 h.g2.c498 (neg2 b31) (neg2 b35) (neg2 b45) (neg2 b49)

theorem d3909 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 63 ∨ v 48 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b8 : v 8 := u5x0 (d3900 v h) (neg2 b49) b63 b48 (neg2 b92)
  have b47 : v 47 := u5x0 (d3906 v h) (neg2 b49) b63 b48 (neg2 b92)
  have b62 : ¬ v 62 := u5x0 (d3908 v h) (neg2 b49) b63 b48 (neg2 b92)
  have b29 : v 29 := u4x0 h.g5.c931 b33 b60 b62
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  have b56 : ¬ v 56 := u4x3 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b54)
  have b53 : v 53 := u5x0 (d2415 v h) b56 b78 b66 (neg2 b92)
  have b65 : v 65 := u6x0 (d2456 v h) b66 (neg2 b53) (neg2 b8) b62 b63
  have b18 : ¬ v 18 := u5x0 (d1495 v h) (neg2 b8) b60 b62 (neg2 b53)
  exact u3x3 h.g8.c1440 (neg2 b92) (neg2 b65) b18

theorem d3910 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 35 ∨ ¬ v 46 ∨ v 8 ∨ ¬ v 7 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b59 : ¬ v 59 := u3x0 (d1869 v h) b14 b8
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b18 : ¬ v 18 := u5x1 (d3413 v h) (neg2 b46) b61 b59 (neg2 b7)
  have b65 : v 65 := u4x3 h.g5.c991 b31 b33 b34
  exact u3x3 h.g8.c1440 (neg2 b92) (neg2 b65) b18

theorem d3911 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ ¬ v 64 ∨ ¬ v 46 ∨ ¬ v 47 ∨ ¬ v 7 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b19 : ¬ v 19 := u4x1 h.g1.c352 (neg2 b18) (neg2 b46) (neg2 b47)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  exact u4x4 h.g4.c800 b16 b19 (neg2 b64) (neg2 b65)

theorem d3912 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 64 ∨ ¬ v 46 ∨ v 61 ∨ ¬ v 47 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b19 : ¬ v 19 := u4x1 h.g1.c352 (neg2 b18) (neg2 b46) (neg2 b47)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  exact u4x4 h.g4.c799 b16 b19 (neg2 b64) b61

theorem d3913 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 26 ∨ ¬ v 27 ∨ v 65 ∨ ¬ v 47 ∨ ¬ v 45 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b52 : ¬ v 52 := u4x2 h.g3.c580 (neg2 b45) (neg2 b47) (neg2 b54)
  have b55 : ¬ v 55 := u4x3 h.g2.c460 (neg2 b26) (neg2 b27) (neg2 b54)
  exact u4x4 h.g7.c1297 b52 b63 b55 b65

end Cached8101.ThreeBackup
