import PEqualNP.Research.L_meta_8101.L_meta_8101_ThreeRup03

namespace Cached8101.ThreeBackup

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d3103 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 14 ∨ v 35 ∨ ¬ v 47 ∨ ¬ v 49 ∨ ¬ v 89 ∨ ¬ v 65 ∨ v 66 ∨ v 62 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b69 : v 69 := u5x2 (d3041 v h) b32 b35 b66 (neg2 b92)
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b72 : ¬ v 72 := u3x0 (d2150 v h) (neg2 b30) (neg2 b29)
  have b64 : v 64 := u5x2 (d2581 v h) (neg2 b29) (neg2 b89) b63 (neg2 b14)
  have b36 : ¬ v 36 := u5x0 (d2141 v h) (neg2 b34) (neg2 b14) (neg2 b8) (neg2 b29)
  have b19 : v 19 := u5x1 (d2216 v h) (neg2 b65) (neg2 b64) (neg2 b30) (neg2 b29)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b39 : v 39 := u8x0 (d3026 v h) b72 (neg2 b14) (neg2 b49) b66 (neg2 b47) (neg2 b92) b62
  have b79 : ¬ v 79 := u7x0 (d2159 v h) b62 (neg2 b49) (neg2 b18) (neg2 b19) (neg2 b47) (neg2 b29)
  have b40 : ¬ v 40 := u4x3 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39)
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b73 : ¬ v 73 := u4x2 h.g5.c1042 b36 b40 b62
  have b38 : ¬ v 38 := u5x1 (d3060 v h) (neg2 b80) (neg2 b39) (neg2 b89) (neg2 b92)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  exact u3x3 h.g7.c1417 (neg2 b89) (neg2 b74) b38

theorem d3104 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 49 ∨ ¬ v 89 ∨ ¬ v 65 ∨ v 66 ∨ ¬ v 13 ∨ v 61 ∨ v 62 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b47 : v 47 := u4x1 h.g6.c1180 b44 b48 b61
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b46 : ¬ v 46 := u4x2 h.g1.c249 (neg2 b8) (neg2 b14) (neg2 b49)
  have b32 : v 32 := u12x0 (d3103 v h) (neg2 b14) b35 (neg2 b47) (neg2 b49) (neg2 b89) (neg2 b65) b66 b62 (neg2 b92) b63 (neg2 b8)
  have b34 : ¬ v 34 := u5x2 (d2372 v h) (neg2 b47) (neg2 b33) (neg2 b32) b66
  have b31 : ¬ v 31 := u14x4 (d3042 v h) (neg2 b14) b46 (neg2 b32) (neg2 b49) b66 (neg2 b47) (neg2 b89) b63 b61 (neg2 b92) (neg2 b13) b62 b48
  exact u4x4 h.g5.c975 b31 b63 b34 b35

theorem d3105 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 89 ∨ ¬ v 65 ∨ v 66 ∨ ¬ v 13 ∨ v 61 ∨ v 62 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b47 : v 47 := u4x1 h.g6.c1180 b44 b48 b61
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b14 : ¬ v 14 := u13x0 (d3104 v h) (neg2 b49) (neg2 b89) (neg2 b65) b66 (neg2 b13) b61 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8) b48
  have b32 : v 32 := u14x1 (d3094 v h) (neg2 b49) b66 b14 (neg2 b89) (neg2 b65) (neg2 b13) b61 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8) b48
  have b34 : ¬ v 34 := u5x2 (d2372 v h) (neg2 b47) (neg2 b33) (neg2 b32) b66
  have b19 : ¬ v 19 := u4x1 h.g1.c310 (neg2 b18) (neg2 b32) (neg2 b33)
  have b31 : v 31 := u4x0 h.g5.c975 b63 b34 b35
  have b64 : ¬ v 64 := u4x2 h.g4.c773 b15 b19 (neg2 b65)
  have b6 : ¬ v 6 := u4x0 h.g0.c201 (neg2 b8) (neg2 b31) (neg2 b32)
  exact u3x3 (d1857 v h) b14 b64 b6

theorem d3106 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 61 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : ¬ v 7 := u7x0 (d3099 v h) b61 (neg2 b33) (neg2 b92) b63 b48 (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u6x0 (d3093 v h) (neg2 b33) (neg2 b92) b63 b48 (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b5 : ¬ v 5 := u11x0 (d3102 v h) b66 (neg2 b13) b7 b61 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8) b48
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b49 : ¬ v 49 := u12x0 (d3105 v h) (neg2 b89) (neg2 b65) b66 (neg2 b13) b61 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8) b48
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b6 : ¬ v 6 := u6x0 (d2450 v h) b49 (neg2 b45) (neg2 b92) b66 (neg2 b8)
  have b43 : ¬ v 43 := u3x0 (d1827 v h) (neg2 b46) (neg2 b8)
  have b47 : v 47 := u4x1 h.g6.c1155 b43 b48 b49
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b19 : ¬ v 19 := u4x1 h.g1.c352 (neg2 b18) (neg2 b46) (neg2 b47)
  have b35 : v 35 := u6x0 (d3037 v h) b19 b31 (neg2 b89) (neg2 b65) b63
  have b64 : ¬ v 64 := u4x2 h.g4.c773 b15 b19 (neg2 b65)
  have b14 : ¬ v 14 := u12x0 (d3038 v h) (neg2 b35) (neg2 b46) (neg2 b45) b66 (neg2 b47) (neg2 b33) (neg2 b89) b63 (neg2 b92) b7 b62
  exact u3x3 (d1857 v h) b14 b64 b6

theorem d3107 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 69 ∨ v 72 ∨ ¬ v 23 ∨ ¬ v 13 ∨ v 61 ∨ v 62 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b44 : ¬ v 44 := u5x0 (d3018 v h) (neg2 b5) b63 (neg2 b13) b48
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b47 : v 47 := u4x1 h.g6.c1180 b44 b48 b61
  have b89 : ¬ v 89 := u3x0 h.g7.c1415 (neg2 b68) b24
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b45 : v 45 := u5x0 (d2903 v h) b75 (neg2 b88) b63 b48
  have b73 : ¬ v 73 := u6x0 (d2928 v h) b61 (neg2 b88) (neg2 b45) (neg2 b47) (neg2 b5)
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b39 : v 39 := u3x2 h.g8.c1442 (neg2 b92) (neg2 b74)
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b36 : ¬ v 36 := u3x0 (d1821 v h) (neg2 b39) (neg2 b8)
  have b34 : v 34 := u4x2 h.g5.c974 b31 b63 (neg2 b71)
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b40 : ¬ v 40 := u4x3 h.g2.c478 (neg2 b32) (neg2 b33) (neg2 b39)
  have b41 : ¬ v 41 := u4x3 h.g2.c479 (neg2 b32) (neg2 b34) (neg2 b39)
  exact u4x4 h.g5.c1045 b36 b40 b41 b62

theorem d3108 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 66 ∨ v 61 ∨ v 62 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b43 : v 43 := u4x0 h.g6.c1153 b47 b48 b62
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  exact u3x3 (d2318 v h) (neg2 b66) (neg2 b43) (neg2 b44)

theorem d3109 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 89 ∨ ¬ v 66 ∨ ¬ v 13 ∨ v 7 ∨ v 61 ∨ v 62 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b47 : v 47 := u5x0 (d3108 v h) (neg2 b66) b61 b62 b48
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b6 : ¬ v 6 := u3x2 (d1808 v h) (neg2 b22) (neg2 b24)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b39 : v 39 := u11x1 (d3098 v h) (neg2 b49) b69 b72 (neg2 b89) (neg2 b13) b61 (neg2 b33) (neg2 b92) b63 b48
  have b31 : v 31 := u5x0 (d1998 v h) (neg2 b89) b35 b69 b63
  have b54 : ¬ v 54 := u8x0 (d2974 v h) b78 (neg2 b31) (neg2 b33) (neg2 b49) (neg2 b47) (neg2 b89) b63
  have b14 : ¬ v 14 := u16x0 (d3046 v h) b54 (neg2 b39) (neg2 b49) b78 b72 (neg2 b23) (neg2 b22) (neg2 b47) (neg2 b24) (neg2 b89) b63 b61 (neg2 b92) b7 b62
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  have b51 : v 51 := u4x0 h.g6.c1282 b54 b59 b61
  have b50 : v 50 := u7x6 (d2010 v h) b54 b61 (neg2 b89) (neg2 b24) b59 (neg2 b23)
  exact u3x3 (d2269 v h) (neg2 b66) (neg2 b50) (neg2 b51)

theorem d3110 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : ¬ v 62 := u6x0 (d3093 v h) (neg2 b33) (neg2 b92) b63 b48 (neg2 b60)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b7 : ¬ v 7 := u7x0 (d3099 v h) b61 (neg2 b33) (neg2 b92) b63 b48 (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b66 : v 66 := u7x0 (d3106 v h) b61 (neg2 b33) (neg2 b92) b63 b48 (neg2 b60)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b5 : ¬ v 5 := u12x0 (d3107 v h) b69 b72 (neg2 b23) (neg2 b13) b61 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8) b48
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b6 : ¬ v 6 := u3x2 (d1808 v h) (neg2 b22) (neg2 b24)
  have b47 : v 47 := u5x0 (d3108 v h) (neg2 b66) b61 b62 b48
  have b49 : ¬ v 49 := u11x0 (d3109 v h) (neg2 b89) (neg2 b66) (neg2 b13) b7 b61 b62 (neg2 b33) (neg2 b92) b63 b48
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b39 : v 39 := u10x0 (d2993 v h) (neg2 b35) b72 (neg2 b33) b61 (neg2 b92) (neg2 b45) (neg2 b47) (neg2 b13) b63
  have b54 : ¬ v 54 := u8x0 (d2008 v h) (neg2 b45) (neg2 b47) (neg2 b33) (neg2 b89) (neg2 b35) b63 b78
  have b14 : ¬ v 14 := u16x0 (d3044 v h) b54 (neg2 b39) (neg2 b35) b78 b72 (neg2 b23) (neg2 b22) (neg2 b33) (neg2 b24) (neg2 b89) b63 b61 (neg2 b92) b7 b62
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  have b51 : v 51 := u4x0 h.g6.c1282 b54 b59 b61
  have b50 : v 50 := u7x6 (d2010 v h) b54 b61 (neg2 b89) (neg2 b24) b59 (neg2 b23)
  exact u3x3 (d2269 v h) (neg2 b66) (neg2 b50) (neg2 b51)

theorem d3111 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 5 ∨ v 66 ∨ ¬ v 61 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b12 : v 12 := u5x3 (d2308 v h) (neg2 b61) (neg2 b5) (neg2 b7) (neg2 b92)
  have b89 : ¬ v 89 := u3x0 h.g7.c1414 (neg2 b61) b6
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b32 : ¬ v 32 := u7x0 (d3092 v h) (neg2 b88) (neg2 b12) (neg2 b7) (neg2 b5) b63 (neg2 b8)
  exact u10x10 (d3091 v h) b32 b66 (neg2 b88) (neg2 b12) (neg2 b7) (neg2 b5) (neg2 b92) b63 (neg2 b8) b48

theorem d3112 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 35 ∨ ¬ v 49 ∨ ¬ v 43 ∨ ¬ v 6 ∨ ¬ v 89 ∨ ¬ v 13 ∨ v 7 ∨ ¬ v 5 ∨ v 66 ∨ v 62 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b74 : ¬ v 74 := u5x0 (d1946 v h) (neg2 b92) (neg2 b89) (neg2 b8) (neg2 b6)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b69 : v 69 := u5x2 (d3041 v h) b32 b35 b66 (neg2 b92)
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b72 : ¬ v 72 := u3x0 (d2150 v h) (neg2 b30) (neg2 b29)
  have b19 : v 19 := u6x1 (d3037 v h) b35 b31 (neg2 b89) (neg2 b65) b63
  have b64 : v 64 := u4x2 h.g5.c969 b31 b63 b35
  have b38 : ¬ v 38 := u8x0 (d2276 v h) b72 (neg2 b8) (neg2 b92) (neg2 b13) (neg2 b5) (neg2 b6) b66
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b42 : v 42 := u4x3 h.g5.c1080 b38 b63 (neg2 b73)
  have b36 : ¬ v 36 := u4x0 h.g3.c531 (neg2 b42) (neg2 b43) (neg2 b49)
  have b40 : v 40 := u4x1 h.g5.c1042 b36 (neg2 b73) b62
  have b54 : ¬ v 54 := u9x0 (d2855 v h) (neg2 b40) (neg2 b42) (neg2 b19) (neg2 b34) (neg2 b64) b66 (neg2 b65) (neg2 b33)
  have b80 : v 80 := u4x2 (d1595 v h) b50 b62 b54
  have b53 : v 53 := u5x2 (d2342 v h) (neg2 b92) b7 b50 b54
  have b52 : v 52 := u3x2 h.g7.c1419 (neg2 b89) (neg2 b80)
  exact u4x4 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b52) (neg2 b53)

theorem d3113 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 49 ∨ ¬ v 43 ∨ ¬ v 6 ∨ ¬ v 89 ∨ ¬ v 13 ∨ v 7 ∨ ¬ v 5 ∨ v 66 ∨ v 62 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b32 : v 32 := u15x0 (d3112 v h) b35 (neg2 b49) (neg2 b43) (neg2 b6) (neg2 b89) (neg2 b13) b7 (neg2 b5) b66 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8)
  have b19 : ¬ v 19 := u4x1 h.g1.c310 (neg2 b18) (neg2 b32) (neg2 b33)
  have b31 : ¬ v 31 := u4x2 h.g0.c201 (neg2 b6) (neg2 b8) (neg2 b32)
  exact u6x6 (d3037 v h) b35 b19 b31 (neg2 b89) (neg2 b65) b63

theorem d3114 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 35 ∨ ¬ v 49 ∨ ¬ v 43 ∨ v 74 ∨ ¬ v 6 ∨ ¬ v 13 ∨ ¬ v 5 ∨ v 66 ∨ v 62 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b38 : ¬ v 38 := u8x0 (d2276 v h) b72 (neg2 b8) (neg2 b92) (neg2 b13) (neg2 b5) (neg2 b6) b66
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b42 : v 42 := u4x3 h.g5.c1080 b38 b63 (neg2 b73)
  have b40 : ¬ v 40 := u4x2 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b42)
  have b36 : ¬ v 36 := u4x0 h.g3.c531 (neg2 b42) (neg2 b43) (neg2 b49)
  exact u4x4 h.g5.c1042 b36 b40 (neg2 b73) b62

theorem d3115 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 54 ∨ ¬ v 6 ∨ ¬ v 89 ∨ v 7 ∨ v 62 ∨ ¬ v 92 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b80 : v 80 := u4x2 (d1595 v h) b50 b62 b54
  have b53 : v 53 := u5x2 (d2342 v h) (neg2 b92) b7 b50 b54
  have b52 : v 52 := u3x2 h.g7.c1419 (neg2 b89) (neg2 b80)
  exact u4x4 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b52) (neg2 b53)

theorem d3116 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 6 ∨ ¬ v 89 ∨ ¬ v 13 ∨ v 7 ∨ ¬ v 5 ∨ v 66 ∨ v 62 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b74 : ¬ v 74 := u5x0 (d1946 v h) (neg2 b92) (neg2 b89) (neg2 b8) (neg2 b6)
  have b44 : ¬ v 44 := u5x0 (d3018 v h) (neg2 b5) b63 (neg2 b13) b48
  have b43 : v 43 := u4x0 h.g6.c1153 b47 b48 b62
  have b49 : v 49 := u4x3 h.g6.c1182 b44 b47 b48
  have b35 : v 35 := u14x0 (d3113 v h) (neg2 b49) (neg2 b43) (neg2 b6) (neg2 b89) (neg2 b13) b7 (neg2 b5) b66 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8)
  have b72 : v 72 := u14x0 (d3114 v h) (neg2 b35) (neg2 b49) (neg2 b43) b74 (neg2 b6) (neg2 b13) (neg2 b5) b66 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8)
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b78 : ¬ v 78 := u2x0 (d1616 v h) (neg2 b72)
  have b42 : ¬ v 42 := u4x1 h.g3.c531 (neg2 b36) (neg2 b43) (neg2 b49)
  have b38 : ¬ v 38 := u3x0 (d1820 v h) (neg2 b36) (neg2 b6)
  have b64 : v 64 := u4x2 h.g5.c1077 b38 b63 b42
  have b19 : v 19 := u4x1 h.g4.c772 b15 (neg2 b64) b62
  have b54 : ¬ v 54 := u8x0 (d2852 v h) (neg2 b19) b78 (neg2 b35) b66 (neg2 b18) (neg2 b92) (neg2 b33)
  have b50 : v 50 := u8x0 (d3115 v h) b54 (neg2 b6) (neg2 b89) b7 b62 (neg2 b92) (neg2 b8)
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b56 : ¬ v 56 := u4x3 h.g3.c573 (neg2 b43) (neg2 b49) (neg2 b50)
  exact u5x5 (d2415 v h) b53 b56 b78 b66 (neg2 b92)

theorem d3117 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 35 ∨ ¬ v 49 ∨ ¬ v 47 ∨ v 23 ∨ ¬ v 6 ∨ ¬ v 89 ∨ v 7 ∨ v 66 ∨ v 62 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b69 : v 69 := u5x2 (d3041 v h) b32 b35 b66 (neg2 b92)
  have b67 : v 67 := u4x2 h.g5.c996 b32 b66 b35
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b26 : v 26 := u4x1 h.g4.c881 b23 (neg2 b67) (neg2 b68)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b52 : v 52 := u7x0 (d2096 v h) (neg2 b49) b63 (neg2 b47) b62 (neg2 b89) b50
  have b54 : v 54 := u8x1 (d3115 v h) b50 (neg2 b6) (neg2 b89) b7 b62 (neg2 b92) (neg2 b8)
  exact u4x4 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b52) (neg2 b54)

theorem d3118 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 47 ∨ v 23 ∨ ¬ v 6 ∨ ¬ v 89 ∨ v 7 ∨ v 66 ∨ v 62 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b32 : v 32 := u13x0 (d3117 v h) b35 (neg2 b49) (neg2 b47) b23 (neg2 b6) (neg2 b89) b7 b66 b62 (neg2 b92) b63 (neg2 b8)
  have b34 : ¬ v 34 := u5x2 (d2372 v h) (neg2 b47) (neg2 b33) (neg2 b32) b66
  have b31 : ¬ v 31 := u4x2 h.g0.c201 (neg2 b6) (neg2 b8) (neg2 b32)
  exact u4x4 h.g5.c975 b31 b63 b34 b35

theorem d3119 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 13 ∨ ¬ v 5 ∨ v 66 ∨ ¬ v 61 ∨ v 62 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b7 : ¬ v 7 := u8x0 (d3111 v h) (neg2 b5) b66 (neg2 b61) (neg2 b92) b63 (neg2 b8) b48
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b6 : v 6 := u3x2 h.g7.c1414 (neg2 b89) (neg2 b61)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b47 : v 47 := u13x0 (d3116 v h) (neg2 b6) (neg2 b89) (neg2 b13) b7 (neg2 b5) b66 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8) b48
  have b49 : ¬ v 49 := u12x0 (d3118 v h) (neg2 b47) b23 (neg2 b6) (neg2 b89) b7 b66 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8)
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  exact u6x6 (d2450 v h) (neg2 b6) b49 (neg2 b45) (neg2 b92) b66 (neg2 b8)

theorem d3120 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 66 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b61 : v 61 := u6x0 (d3110 v h) (neg2 b33) (neg2 b92) b63 b48 (neg2 b60)
  have b62 : ¬ v 62 := u6x0 (d3093 v h) (neg2 b33) (neg2 b92) b63 b48 (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b7 : ¬ v 7 := u8x0 (d3111 v h) (neg2 b5) b66 (neg2 b61) (neg2 b92) b63 (neg2 b8) b48
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b44 : ¬ v 44 := u5x0 (d3018 v h) (neg2 b5) b63 (neg2 b13) b48
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b89 : ¬ v 89 := u11x0 (d3119 v h) (neg2 b13) (neg2 b5) b66 (neg2 b61) b62 (neg2 b33) (neg2 b92) b63 (neg2 b8) b48
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b45 : v 45 := u5x0 (d2903 v h) b75 (neg2 b88) b63 b48
  have b49 : ¬ v 49 := u4x3 h.g0.c120 (neg2 b5) (neg2 b13) (neg2 b45)
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b47 : v 47 := u4x1 h.g6.c1182 b44 b48 b49
  have b6 : ¬ v 6 := u6x0 (d2450 v h) b49 (neg2 b45) (neg2 b92) b66 (neg2 b8)
  have b69 : v 69 := u7x6 (d2797 v h) (neg2 b33) (neg2 b47) (neg2 b92) (neg2 b45) (neg2 b46) (neg2 b88)
  have b32 : ¬ v 32 := u4x0 h.g2.c499 (neg2 b33) (neg2 b46) (neg2 b47)
  have b12 : v 12 := u3x1 (d1862 v h) (neg2 b61) b6
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b35 : v 35 := u5x0 (d3082 v h) b32 (neg2 b12) b66 (neg2 b92)
  exact u3x3 (d1782 v h) (neg2 b13) (neg2 b30) (neg2 b35)

theorem d3121 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 54 ∨ ¬ v 73 ∨ ¬ v 19 ∨ ¬ v 64 ∨ v 11 ∨ v 12 ∨ ¬ v 34 ∨ ¬ v 43 ∨ v 47 ∨ v 75 ∨ ¬ v 49 ∨ ¬ v 7 ∨ ¬ v 65 ∨ v 66 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 87 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b36 : ¬ v 36 := u4x0 h.g3.c531 (neg2 b42) (neg2 b43) (neg2 b49)
  have b40 : v 40 := u12x0 (d2401 v h) (neg2 b49) b47 b11 b12 b36 (neg2 b7) b87 (neg2 b73) b75 (neg2 b42) (neg2 b92)
  exact u9x9 (d2855 v h) (neg2 b54) (neg2 b40) (neg2 b42) (neg2 b19) (neg2 b34) (neg2 b64) b66 (neg2 b65) (neg2 b33)

theorem d3122 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 73 ∨ v 72 ∨ ¬ v 6 ∨ v 66 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b39 : v 39 := u5x0 (d2396 v h) b42 b66 b72 (neg2 b92)
  have b38 : v 38 := u4x0 h.g5.c1080 b63 (neg2 b73) b42
  exact u4x4 h.g0.c222 (neg2 b6) (neg2 b8) (neg2 b38) (neg2 b39)

theorem d3123 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 35 ∨ ¬ v 43 ∨ v 47 ∨ v 75 ∨ ¬ v 49 ∨ ¬ v 7 ∨ ¬ v 6 ∨ ¬ v 89 ∨ ¬ v 65 ∨ v 66 ∨ v 62 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b74 : ¬ v 74 := u5x0 (d1946 v h) (neg2 b92) (neg2 b89) (neg2 b8) (neg2 b6)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b69 : v 69 := u5x2 (d3041 v h) b32 b35 b66 (neg2 b92)
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  have b12 : ¬ v 12 := u5x2 (d3082 v h) b35 b32 b66 (neg2 b92)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b72 : ¬ v 72 := u3x0 (d2150 v h) (neg2 b30) (neg2 b29)
  have b11 : ¬ v 11 := u3x0 (d1781 v h) (neg2 b30) (neg2 b34)
  have b64 : v 64 := u4x2 h.g5.c969 b31 b63 b35
  have b19 : v 19 := u6x1 (d3037 v h) b35 b31 (neg2 b89) (neg2 b65) b63
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b42 : v 42 := u8x0 (d3122 v h) (neg2 b73) b72 (neg2 b6) b66 (neg2 b92) b63 (neg2 b8)
  have b54 : ¬ v 54 := u18x1 (d3121 v h) (neg2 b42) (neg2 b73) (neg2 b19) (neg2 b64) b11 b12 (neg2 b34) (neg2 b43) b47 b75 (neg2 b49) (neg2 b7) (neg2 b65) b66 (neg2 b33) (neg2 b92) b87
  have b53 : ¬ v 53 := u6x4 (d2460 v h) b54 (neg2 b7) (neg2 b60) b62 (neg2 b8)
  have b80 : v 80 := u4x2 (d1595 v h) b50 b62 b54
  exact u3x3 h.g8.c1444 (neg2 b92) (neg2 b80) b53

theorem d3124 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 43 ∨ ¬ v 60 ∨ v 47 ∨ v 75 ∨ ¬ v 49 ∨ ¬ v 7 ∨ ¬ v 6 ∨ ¬ v 89 ∨ ¬ v 65 ∨ v 66 ∨ v 62 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b32 : v 32 := u17x0 (d3123 v h) b35 (neg2 b43) b47 b75 (neg2 b49) (neg2 b7) (neg2 b6) (neg2 b89) (neg2 b65) b66 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8) (neg2 b60)
  have b34 : ¬ v 34 := u6x4 (d2376 v h) (neg2 b65) (neg2 b7) (neg2 b92) (neg2 b33) (neg2 b32)
  have b31 : ¬ v 31 := u4x2 h.g0.c201 (neg2 b6) (neg2 b8) (neg2 b32)
  exact u4x4 h.g5.c975 b31 b63 b34 b35

theorem d3125 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 35 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 74 ∨ ¬ v 6 ∨ v 66 ∨ v 62 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b42 : v 42 := u8x0 (d3122 v h) (neg2 b73) b72 (neg2 b6) b66 (neg2 b92) b63 (neg2 b8)
  have b40 : ¬ v 40 := u4x2 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b42)
  have b36 : ¬ v 36 := u4x0 h.g3.c531 (neg2 b42) (neg2 b43) (neg2 b49)
  exact u4x4 h.g5.c1042 b36 b40 (neg2 b73) b62

theorem d3126 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 7 ∨ v 66 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : ¬ v 5 := u7x0 (d3120 v h) b66 (neg2 b33) (neg2 b92) b63 b48 (neg2 b60)
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b49 : v 49 := u8x0 (d3095 v h) b66 b5 (neg2 b7) (neg2 b92) b63 b48 (neg2 b60)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b61 : v 61 := u6x0 (d3110 v h) (neg2 b33) (neg2 b92) b63 b48 (neg2 b60)
  have b6 : v 6 := u3x2 h.g7.c1414 (neg2 b89) (neg2 b61)
  have b74 : ¬ v 74 := u5x0 (d1946 v h) (neg2 b92) (neg2 b89) (neg2 b8) (neg2 b6)
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b62 : ¬ v 62 := u6x0 (d3093 v h) (neg2 b33) (neg2 b92) b63 b48 (neg2 b60)
  have b43 : v 43 := u4x0 h.g6.c1153 b47 b48 b62
  have b35 : v 35 := u16x0 (d3124 v h) (neg2 b43) (neg2 b60) b47 b75 (neg2 b49) (neg2 b7) (neg2 b6) (neg2 b89) (neg2 b65) b66 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8)
  have b72 : v 72 := u12x0 (d3125 v h) (neg2 b35) (neg2 b43) (neg2 b49) b74 (neg2 b6) b66 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8)
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b78 : ¬ v 78 := u2x0 (d1616 v h) (neg2 b72)
  have b42 : ¬ v 42 := u4x1 h.g3.c531 (neg2 b36) (neg2 b43) (neg2 b49)
  have b38 : ¬ v 38 := u3x0 (d1820 v h) (neg2 b36) (neg2 b6)
  have b64 : v 64 := u4x2 h.g5.c1077 b38 b63 b42
  have b19 : v 19 := u4x1 h.g4.c772 b15 (neg2 b64) b62
  have b54 : ¬ v 54 := u8x0 (d2852 v h) (neg2 b19) b78 (neg2 b35) b66 (neg2 b18) (neg2 b92) (neg2 b33)
  have b53 : ¬ v 53 := u6x4 (d2460 v h) b54 (neg2 b7) (neg2 b60) b62 (neg2 b8)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b56 : v 56 := u5x1 (d2415 v h) b53 b78 b66 (neg2 b92)
  have b50 : v 50 := u4x0 (d1595 v h) b62 b80 b54
  exact u4x4 h.g3.c573 (neg2 b43) (neg2 b49) (neg2 b50) (neg2 b56)

theorem d3127 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 35 ∨ ¬ v 47 ∨ ¬ v 49 ∨ ¬ v 6 ∨ ¬ v 89 ∨ v 66 ∨ v 62 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  have b69 : v 69 := u5x2 (d3041 v h) b32 b35 b66 (neg2 b92)
  have b67 : v 67 := u4x2 h.g5.c996 b32 b66 b35
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b26 : v 26 := u4x1 h.g4.c853 b22 (neg2 b67) b62
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b52 : v 52 := u7x0 (d2096 v h) (neg2 b49) b63 (neg2 b47) b62 (neg2 b89) b50
  have b53 : ¬ v 53 := u4x3 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b52)
  have b54 : ¬ v 54 := u4x3 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b52)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  exact u4x4 (d1595 v h) b50 b62 b80 b54

theorem d3128 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 66 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b61 : v 61 := u6x0 (d3110 v h) (neg2 b33) (neg2 b92) b63 b48 (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b5 : ¬ v 5 := u7x0 (d3120 v h) b66 (neg2 b33) (neg2 b92) b63 b48 (neg2 b60)
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b6 : v 6 := u3x2 h.g7.c1414 (neg2 b89) (neg2 b61)
  have b62 : ¬ v 62 := u6x0 (d3093 v h) (neg2 b33) (neg2 b92) b63 b48 (neg2 b60)
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b49 : v 49 := u8x0 (d3095 v h) b66 b5 (neg2 b7) (neg2 b92) b63 b48 (neg2 b60)
  have b47 : v 47 := u8x0 (d3126 v h) (neg2 b7) b66 (neg2 b33) (neg2 b92) b63 b48 (neg2 b60)
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b32 : v 32 := u11x0 (d3127 v h) b35 (neg2 b47) (neg2 b49) (neg2 b6) (neg2 b89) b66 b62 (neg2 b92) b63 (neg2 b8)
  have b34 : ¬ v 34 := u5x2 (d2372 v h) (neg2 b47) (neg2 b33) (neg2 b32) b66
  have b31 : ¬ v 31 := u4x2 h.g0.c201 (neg2 b6) (neg2 b8) (neg2 b32)
  exact u4x4 h.g5.c975 b31 b63 b34 b35

theorem d3129 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 35 ∨ ¬ v 49 ∨ ¬ v 43 ∨ v 7 ∨ ¬ v 6 ∨ ¬ v 89 ∨ ¬ v 65 ∨ v 66 ∨ v 62 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b74 : ¬ v 74 := u5x0 (d1946 v h) (neg2 b92) (neg2 b89) (neg2 b8) (neg2 b6)
  have b69 : v 69 := u5x2 (d3041 v h) b32 b35 b66 (neg2 b92)
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b72 : ¬ v 72 := u3x0 (d2150 v h) (neg2 b30) (neg2 b29)
  have b54 : v 54 := u8x1 (d3115 v h) b50 (neg2 b6) (neg2 b89) b7 b62 (neg2 b92) (neg2 b8)
  have b64 : v 64 := u4x2 h.g5.c969 b31 b63 b35
  have b19 : v 19 := u6x1 (d3037 v h) b35 b31 (neg2 b89) (neg2 b65) b63
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b42 : v 42 := u8x0 (d3122 v h) (neg2 b73) b72 (neg2 b6) b66 (neg2 b92) b63 (neg2 b8)
  have b36 : ¬ v 36 := u4x0 h.g3.c531 (neg2 b42) (neg2 b43) (neg2 b49)
  have b40 : ¬ v 40 := u9x1 (d2855 v h) (neg2 b54) (neg2 b42) (neg2 b19) (neg2 b34) (neg2 b64) b66 (neg2 b65) (neg2 b33)
  exact u4x4 h.g5.c1042 b36 b40 (neg2 b73) b62

theorem d3130 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 49 ∨ ¬ v 43 ∨ v 7 ∨ ¬ v 6 ∨ ¬ v 89 ∨ ¬ v 65 ∨ v 66 ∨ v 62 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b32 : v 32 := u14x0 (d3129 v h) b35 (neg2 b49) (neg2 b43) b7 (neg2 b6) (neg2 b89) (neg2 b65) b66 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8)
  have b19 : ¬ v 19 := u4x1 h.g1.c310 (neg2 b18) (neg2 b32) (neg2 b33)
  have b31 : ¬ v 31 := u4x2 h.g0.c201 (neg2 b6) (neg2 b8) (neg2 b32)
  exact u6x6 (d3037 v h) b35 b19 b31 (neg2 b89) (neg2 b65) b63

theorem d3131 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 7 ∨ ¬ v 6 ∨ ¬ v 89 ∨ ¬ v 65 ∨ v 66 ∨ v 62 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b74 : ¬ v 74 := u5x0 (d1946 v h) (neg2 b92) (neg2 b89) (neg2 b8) (neg2 b6)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b46 : ¬ v 46 := u3x1 (d1827 v h) (neg2 b43) (neg2 b8)
  have b49 : v 49 := u4x3 h.g6.c1218 b46 b66 b48
  have b35 : v 35 := u13x0 (d3130 v h) (neg2 b49) (neg2 b43) b7 (neg2 b6) (neg2 b89) (neg2 b65) b66 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8)
  have b72 : v 72 := u12x0 (d3125 v h) (neg2 b35) (neg2 b43) (neg2 b49) b74 (neg2 b6) b66 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8)
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b78 : ¬ v 78 := u2x0 (d1616 v h) (neg2 b72)
  have b42 : ¬ v 42 := u4x1 h.g3.c531 (neg2 b36) (neg2 b43) (neg2 b49)
  have b38 : ¬ v 38 := u3x0 (d1820 v h) (neg2 b36) (neg2 b6)
  have b64 : v 64 := u4x2 h.g5.c1077 b38 b63 b42
  have b19 : v 19 := u4x1 h.g4.c772 b15 (neg2 b64) b62
  have b54 : ¬ v 54 := u8x0 (d2852 v h) (neg2 b19) b78 (neg2 b35) b66 (neg2 b18) (neg2 b92) (neg2 b33)
  have b50 : v 50 := u8x0 (d3115 v h) b54 (neg2 b6) (neg2 b89) b7 b62 (neg2 b92) (neg2 b8)
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b56 : ¬ v 56 := u4x3 h.g3.c573 (neg2 b43) (neg2 b49) (neg2 b50)
  exact u5x5 (d2415 v h) b53 b56 b78 b66 (neg2 b92)

theorem d3132 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 47 ∨ ¬ v 6 ∨ ¬ v 89 ∨ v 66 ∨ v 62 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b32 : v 32 := u11x0 (d3127 v h) b35 (neg2 b47) (neg2 b49) (neg2 b6) (neg2 b89) b66 b62 (neg2 b92) b63 (neg2 b8)
  have b34 : ¬ v 34 := u5x2 (d2372 v h) (neg2 b47) (neg2 b33) (neg2 b32) b66
  have b31 : ¬ v 31 := u4x2 h.g0.c201 (neg2 b6) (neg2 b8) (neg2 b32)
  exact u4x4 h.g5.c975 b31 b63 b34 b35

theorem d3133 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 6 ∨ v 48 ∨ ¬ v 89 ∨ ¬ v 65 ∨ v 66 ∨ v 62 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b43 : ¬ v 43 := u12x0 (d3131 v h) b7 (neg2 b6) (neg2 b89) (neg2 b65) b66 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8) b48
  have b47 : v 47 := u4x1 h.g6.c1153 b43 b48 b62
  have b49 : ¬ v 49 := u10x0 (d3132 v h) (neg2 b47) (neg2 b6) (neg2 b89) b66 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8)
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  exact u6x6 (d2450 v h) (neg2 b6) b49 (neg2 b45) (neg2 b92) b66 (neg2 b8)

theorem d3134 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b61 : v 61 := u6x0 (d3110 v h) (neg2 b33) (neg2 b92) b63 b48 (neg2 b60)
  have b62 : ¬ v 62 := u6x0 (d3093 v h) (neg2 b33) (neg2 b92) b63 b48 (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b5 : ¬ v 5 := u7x0 (d3120 v h) b66 (neg2 b33) (neg2 b92) b63 b48 (neg2 b60)
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b6 : v 6 := u3x2 h.g7.c1414 (neg2 b89) (neg2 b61)
  have b7 : ¬ v 7 := u7x0 (d3128 v h) b66 (neg2 b33) (neg2 b92) b63 b48 (neg2 b60)
  exact u11x11 (d3133 v h) b7 (neg2 b6) b48 (neg2 b89) (neg2 b65) b66 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8)

theorem d3135 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 22 ∨ ¬ v 61 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b6 : v 6 := u3x2 h.g7.c1414 (neg2 b89) (neg2 b61)
  exact u3x3 (d1808 v h) (neg2 b22) (neg2 b24) (neg2 b6)

theorem d3136 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 32 ∨ ¬ v 64 ∨ v 62 ∨ ¬ v 33 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b19 : ¬ v 19 := u4x1 h.g1.c310 (neg2 b18) (neg2 b32) (neg2 b33)
  exact u4x4 h.g4.c772 b15 b19 (neg2 b64) b62

theorem d3137 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 65 ∨ ¬ v 34 ∨ ¬ v 47 ∨ ¬ v 45 ∨ ¬ v 33 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b52 : ¬ v 52 := u4x2 h.g3.c580 (neg2 b45) (neg2 b47) (neg2 b54)
  have b55 : ¬ v 55 := u4x3 h.g3.c523 (neg2 b33) (neg2 b34) (neg2 b54)
  exact u4x4 h.g7.c1297 b52 b63 b55 b65

theorem d3138 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 92 ∨ v 63 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b62 : ¬ v 62 := u6x0 (d3093 v h) (neg2 b33) (neg2 b92) b63 b48 (neg2 b60)
  have b61 : v 61 := u6x0 (d3110 v h) (neg2 b33) (neg2 b92) b63 b48 (neg2 b60)
  have b66 : v 66 := u6x0 (d3134 v h) (neg2 b33) (neg2 b92) b63 b48 (neg2 b60)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b89 : ¬ v 89 := u4x0 (d3135 v h) (neg2 b22) (neg2 b61) (neg2 b68)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b5 : v 5 := u3x2 h.g7.c1405 (neg2 b88) (neg2 b60)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b27 : v 27 := u4x2 h.g5.c902 b24 (neg2 b66) (neg2 b68)
  have b12 : ¬ v 12 := u3x2 (d1811 v h) (neg2 b27) (neg2 b22)
  have b11 : ¬ v 11 := u3x1 (d1775 v h) (neg2 b27) (neg2 b23)
  have b7 : ¬ v 7 := u5x2 (d2308 v h) (neg2 b61) (neg2 b5) b12 (neg2 b92)
  have b6 : v 6 := u3x2 (d1862 v h) (neg2 b61) b12
  have b13 : v 13 := u3x2 (d1854 v h) b7 b11
  have b44 : ¬ v 44 := u5x0 (d3018 v h) (neg2 b5) b63 (neg2 b13) b48
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b45 : v 45 := u5x0 (d2903 v h) b75 (neg2 b88) b63 b48
  have b49 : ¬ v 49 := u4x3 h.g0.c120 (neg2 b5) (neg2 b13) (neg2 b45)
  have b47 : v 47 := u4x1 h.g6.c1182 b44 b48 b49
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b34 : v 34 := u4x2 h.g5.c974 b31 b63 (neg2 b71)
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b18 : ¬ v 18 := u6x0 (d3136 v h) (neg2 b32) (neg2 b64) b62 (neg2 b33) (neg2 b8)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b54 : ¬ v 54 := u7x0 (d3137 v h) b65 (neg2 b34) (neg2 b47) (neg2 b45) (neg2 b33) b63
  have b50 : v 50 := u6x0 (d2368 v h) b7 (neg2 b92) b54 (neg2 b34) (neg2 b32)
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  have b55 : ¬ v 55 := u5x2 (d1739 v h) (neg2 b66) (neg2 b68) (neg2 b6) (neg2 b50)
  exact u4x4 h.g7.c1315 b52 b54 b55 b65

theorem d3139 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 44 ∨ v 47 ∨ ¬ v 49 ∨ v 6 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 89 ∨ v 33 ∨ ¬ v 92 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b66 : ¬ v 66 := u2x0 (d1880 v h) b23
  have b80 : ¬ v 80 := u5x0 (d2157 v h) (neg2 b7) (neg2 b92) (neg2 b5) (neg2 b89)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b30 : v 30 := u4x0 (d2979 v h) b71 b61 b33
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b35 : ¬ v 35 := u4x1 h.g2.c494 (neg2 b30) (neg2 b44) (neg2 b49)
  have b69 : v 69 := u5x3 (d1998 v h) b31 (neg2 b89) b35 b63
  have b12 : ¬ v 12 := u5x2 (d3082 v h) b35 b32 b66 (neg2 b92)
  have b67 : v 67 := u4x2 h.g5.c996 b32 b66 b35
  have b19 : v 19 := u6x1 (d3037 v h) b35 b31 (neg2 b89) (neg2 b65) b63
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b14 : v 14 := u3x0 (d1863 v h) b12 b6
  have b26 : v 26 := u4x1 h.g4.c881 b23 (neg2 b67) (neg2 b68)
  have b72 : ¬ v 72 := u3x0 (d2150 v h) (neg2 b30) (neg2 b29)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b73 : v 73 := u8x1 (d2896 v h) b72 (neg2 b26) (neg2 b89) b61 (neg2 b92) (neg2 b7) (neg2 b5)
  have b38 : ¬ v 38 := u8x0 (d2623 v h) (neg2 b26) (neg2 b24) (neg2 b92) b61 (neg2 b7) (neg2 b5) b72
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b42 : v 42 := u4x3 h.g5.c1080 b38 b63 (neg2 b73)
  have b40 : v 40 := u9x2 (d2409 v h) (neg2 b42) b61 (neg2 b49) b47 (neg2 b14) (neg2 b19) (neg2 b18) (neg2 b92)
  have b56 : ¬ v 56 := u7x0 (d2869 v h) (neg2 b40) (neg2 b42) (neg2 b79) (neg2 b44) b61 (neg2 b49)
  have b52 : v 52 := u5x0 (d2004 v h) b56 (neg2 b89) b63 b78
  have b53 : v 53 := u5x0 (d2415 v h) b56 b78 b66 (neg2 b92)
  exact u4x4 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b52) (neg2 b53)

theorem d3140 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 30 ∨ v 6 ∨ v 61 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b70 : v 70 := u6x1 (d1903 v h) b30 b61 b31 b6 b33
  exact u4x4 h.g5.c961 b30 b33 (neg2 b70) b61

theorem d3141 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 61 ∨ v 6 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : ¬ v 31 := u4x2 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b32)
  have b30 : ¬ v 30 := u3x2 (d1779 v h) (neg2 b7) (neg2 b32)
  exact u5x5 (d3140 v h) b31 b30 b6 b61 b33

theorem d3142 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 89 ∨ ¬ v 92 ∨ v 63 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b33 : ¬ v 33 := u5x0 (d3138 v h) (neg2 b92) b63 b48 (neg2 b60)
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b5 : v 5 := u3x0 (d1841 v h) (neg2 b62) (neg2 b60)
  have b7 : v 7 := u3x2 (d1850 v h) (neg2 b60) (neg2 b62)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b66 : ¬ v 66 := u2x0 (d1880 v h) b23
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b49 : v 49 := u6x1 (d2608 v h) b48 b63 (neg2 b7) (neg2 b5) b66
  have b32 : ¬ v 32 := u6x0 (d3141 v h) b61 b6 (neg2 b7) (neg2 b5) b33
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b30 : v 30 := u4x0 (d2979 v h) b71 b61 b33
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b47 : ¬ v 47 := u11x7 (d2902 v h) (neg2 b89) b66 b31 b61 (neg2 b92) (neg2 b49) b63 (neg2 b7) (neg2 b5) b48
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  exact u11x11 (d3139 v h) b32 (neg2 b44) b47 (neg2 b49) b6 (neg2 b7) (neg2 b5) (neg2 b89) b33 (neg2 b92) b63

theorem d3143 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 7 ∨ v 66 ∨ ¬ v 89 ∨ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b49 : v 49 := u6x1 (d2608 v h) b48 b63 (neg2 b7) (neg2 b5) b66
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b61 : ¬ v 61 := u8x3 (d3111 v h) (neg2 b7) (neg2 b5) b66 (neg2 b92) b63 (neg2 b8) b48
  have b32 : ¬ v 32 := u6x0 (d3141 v h) b61 b6 (neg2 b7) (neg2 b5) b33
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b30 : v 30 := u4x0 (d2979 v h) b71 b61 b33
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b47 : ¬ v 47 := u11x7 (d2902 v h) (neg2 b89) b66 b31 b61 (neg2 b92) (neg2 b49) b63 (neg2 b7) (neg2 b5) b48
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  exact u11x11 (d3139 v h) b32 (neg2 b44) b47 (neg2 b49) b6 (neg2 b7) (neg2 b5) (neg2 b89) b33 (neg2 b92) b63

theorem d3144 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 14 ∨ ¬ v 13 ∨ ¬ v 7 ∨ v 66 ∨ ¬ v 89 ∨ v 33 ∨ ¬ v 92 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  have b12 : v 12 := u4x2 h.g4.c705 b6 b63 b14
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b32 : ¬ v 32 := u3x1 (d1779 v h) (neg2 b7) (neg2 b30)
  have b35 : ¬ v 35 := u3x2 (d1782 v h) (neg2 b13) (neg2 b30)
  exact u5x5 (d3082 v h) b35 b32 (neg2 b12) b66 (neg2 b92)

theorem d3146 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 6 ∨ ¬ v 13 ∨ ¬ v 7 ∨ ¬ v 89 ∨ v 63 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : ¬ v 29 := u3x2 (d1815 v h) (neg2 b8) (neg2 b32)
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b7) (neg2 b13) (neg2 b32)
  have b31 : ¬ v 31 := u4x2 h.g0.c201 (neg2 b6) (neg2 b8) (neg2 b32)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  exact u5x5 (d1998 v h) b31 (neg2 b89) b35 b69 b63

theorem d3148 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 40 ∨ ¬ v 42 ∨ v 78 ∨ ¬ v 26 ∨ ¬ v 24 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b52 : ¬ v 52 := u4x2 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b54)
  have b56 : ¬ v 56 := u4x3 h.g3.c566 (neg2 b40) (neg2 b42) (neg2 b54)
  exact u5x5 (d2004 v h) b52 b56 (neg2 b89) b63 b78

theorem d3149 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 43 ∨ v 47 ∨ v 32 ∨ ¬ v 6 ∨ v 75 ∨ ¬ v 49 ∨ ¬ v 7 ∨ v 66 ∨ v 62 ∨ ¬ v 89 ∨ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  have b74 : ¬ v 74 := u5x0 (d1946 v h) (neg2 b92) (neg2 b89) (neg2 b8) (neg2 b6)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b34 : v 34 := u4x2 h.g5.c1020 b32 b33 b35
  have b69 : v 69 := u5x2 (d3041 v h) b32 b35 b66 (neg2 b92)
  have b12 : ¬ v 12 := u5x2 (d3082 v h) b35 b32 b66 (neg2 b92)
  have b67 : v 67 := u4x2 h.g5.c996 b32 b66 b35
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b26 : v 26 := u4x1 h.g4.c853 b22 (neg2 b67) b62
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b72 : ¬ v 72 := u3x0 (d2150 v h) (neg2 b30) (neg2 b29)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b11 : ¬ v 11 := u3x0 (d1781 v h) (neg2 b30) (neg2 b34)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b42 : v 42 := u8x0 (d3122 v h) (neg2 b73) b72 (neg2 b6) b66 (neg2 b92) b63 (neg2 b8)
  have b36 : ¬ v 36 := u4x0 h.g3.c531 (neg2 b42) (neg2 b43) (neg2 b49)
  have b40 : v 40 := u12x0 (d2401 v h) (neg2 b49) b47 b11 b12 b36 (neg2 b7) b87 (neg2 b73) b75 (neg2 b42) (neg2 b92)
  have b54 : ¬ v 54 := u8x0 (d3148 v h) (neg2 b40) (neg2 b42) b78 (neg2 b26) (neg2 b24) (neg2 b89) b63
  have b53 : ¬ v 53 := u6x4 (d2460 v h) b54 (neg2 b7) (neg2 b60) b62 (neg2 b8)
  have b80 : v 80 := u4x2 (d1595 v h) b50 b62 b54
  exact u3x3 h.g8.c1444 (neg2 b92) (neg2 b80) b53

theorem d3150 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 7 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 92 ∨ v 63 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b33 : ¬ v 33 := u5x0 (d3138 v h) (neg2 b92) b63 b48 (neg2 b60)
  have b5 : ¬ v 5 := u9x0 (d3143 v h) (neg2 b7) b66 (neg2 b89) b33 (neg2 b92) b63 (neg2 b8) b48
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8)
  have b6 : v 6 := u9x0 (d3144 v h) b14 (neg2 b13) (neg2 b7) b66 (neg2 b89) b33 (neg2 b92) b63
  have b32 : ¬ v 32 := u7x0 (d3146 v h) (neg2 b6) (neg2 b13) (neg2 b7) (neg2 b89) b63 (neg2 b8)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b49 : v 49 := u8x0 (d3095 v h) b66 b5 (neg2 b7) (neg2 b92) b63 b48 (neg2 b60)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b62 : ¬ v 62 := u6x0 (d3142 v h) (neg2 b89) (neg2 b92) b63 b48 (neg2 b60)
  have b43 : v 43 := u4x0 h.g6.c1153 b47 b48 b62
  have b35 : v 35 := u16x0 (d3149 v h) (neg2 b43) b47 b32 (neg2 b6) b75 (neg2 b49) (neg2 b7) b66 b62 (neg2 b89) b33 (neg2 b92) b63 (neg2 b8) (neg2 b60)
  have b30 : ¬ v 30 := u3x1 (d1782 v h) (neg2 b13) (neg2 b35)
  have b29 : ¬ v 29 := u4x0 h.g2.c489 (neg2 b35) (neg2 b43) (neg2 b49)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b70 : ¬ v 70 := u4x2 h.g5.c934 b29 b33 b62
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d3151 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 92 ∨ v 63 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : ¬ v 62 := u6x0 (d3142 v h) (neg2 b89) (neg2 b92) b63 b48 (neg2 b60)
  have b33 : ¬ v 33 := u5x0 (d3138 v h) (neg2 b92) b63 b48 (neg2 b60)
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b5 : ¬ v 5 := u9x0 (d3143 v h) (neg2 b7) b66 (neg2 b89) b33 (neg2 b92) b63 (neg2 b8) b48
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b49 : v 49 := u8x0 (d3095 v h) b66 b5 (neg2 b7) (neg2 b92) b63 b48 (neg2 b60)
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8)
  have b6 : v 6 := u9x0 (d3144 v h) b14 (neg2 b13) (neg2 b7) b66 (neg2 b89) b33 (neg2 b92) b63
  have b32 : ¬ v 32 := u7x0 (d3146 v h) (neg2 b6) (neg2 b13) (neg2 b7) (neg2 b89) b63 (neg2 b8)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b47 : v 47 := u8x0 (d3150 v h) (neg2 b7) b66 (neg2 b89) (neg2 b92) b63 b48 (neg2 b60)
  have b35 : v 35 := u11x1 (d3127 v h) b32 (neg2 b47) (neg2 b49) (neg2 b6) (neg2 b89) b66 b62 (neg2 b92) b63 (neg2 b8)
  have b30 : ¬ v 30 := u3x1 (d1782 v h) (neg2 b13) (neg2 b35)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b29 : v 29 := u4x0 h.g5.c934 b33 (neg2 b70) b62
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b52 : v 52 := u7x0 (d2096 v h) (neg2 b49) b63 (neg2 b47) b62 (neg2 b89) b50
  have b53 : ¬ v 53 := u4x3 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b52)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b56 : v 56 := u5x1 (d2415 v h) b53 b78 b66 (neg2 b92)
  have b54 : v 54 := u4x3 (d1595 v h) b50 b62 b80
  exact u4x4 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b54) (neg2 b56)

theorem d3152 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 13 ∨ v 7 ∨ v 66 ∨ v 62 ∨ ¬ v 89 ∨ v 33 ∨ ¬ v 92 ∨ v 63 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b44 : ¬ v 44 := u5x0 (d3018 v h) (neg2 b5) b63 (neg2 b13) b48
  have b47 : v 47 := u4x1 h.g6.c1180 b44 b48 b61
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b45 : ¬ v 45 := u4x2 h.g0.c120 (neg2 b5) (neg2 b13) (neg2 b49)
  have b31 : v 31 := u9x0 (d3025 v h) b45 b33 (neg2 b5) b63 b61 (neg2 b13) b7 b48
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  have b35 : ¬ v 35 := u4x3 h.g0.c78 (neg2 b5) (neg2 b13) (neg2 b31)
  have b59 : v 59 := u5x2 (d2638 v h) (neg2 b31) (neg2 b24) (neg2 b5) b61
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b20 : ¬ v 20 := u7x2 (d2094 v h) b30 (neg2 b92) b33 (neg2 b18) b35 b61
  have b14 : v 14 := u4x3 h.g3.c702 b6 b63 (neg2 b59)
  have b32 : v 32 := u5x0 (d3041 v h) b35 b69 b66 (neg2 b92)
  exact u15x15 (d3050 v h) (neg2 b14) b66 (neg2 b49) b20 (neg2 b32) (neg2 b31) (neg2 b47) (neg2 b18) (neg2 b89) b63 b61 (neg2 b92) (neg2 b13) b62 b48

theorem d3153 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 6 ∨ ¬ v 13 ∨ v 7 ∨ v 66 ∨ v 62 ∨ ¬ v 89 ∨ v 33 ∨ ¬ v 92 ∨ v 63 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b49 : ¬ v 49 := u12x0 (d3152 v h) (neg2 b5) b6 (neg2 b13) b7 b66 b62 (neg2 b89) b33 (neg2 b92) b63 b48
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b59 : v 59 := u6x0 (d1596 v h) b49 (neg2 b5) (neg2 b45) (neg2 b24) (neg2 b68)
  have b14 : ¬ v 14 := u12x1 (d3028 v h) (neg2 b89) (neg2 b46) (neg2 b45) b33 (neg2 b5) b63 b61 (neg2 b92) (neg2 b13) b7 b48
  exact u4x4 h.g3.c702 b6 b63 (neg2 b59) b14

theorem d3154 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 49 ∨ ¬ v 47 ∨ v 6 ∨ ¬ v 13 ∨ v 66 ∨ v 62 ∨ ¬ v 89 ∨ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b30 : v 30 := u4x0 (d2979 v h) b71 b61 b33
  have b35 : ¬ v 35 := u3x2 (d1782 v h) (neg2 b13) (neg2 b30)
  have b12 : ¬ v 12 := u5x2 (d3082 v h) b35 b32 b66 (neg2 b92)
  have b14 : ¬ v 14 := u12x1 (d3103 v h) b32 b35 (neg2 b47) (neg2 b49) (neg2 b89) (neg2 b65) b66 b62 (neg2 b92) b63 (neg2 b8)
  exact u3x3 (d1863 v h) b14 b12 b6

theorem d3155 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 47 ∨ v 6 ∨ ¬ v 13 ∨ v 66 ∨ v 62 ∨ ¬ v 89 ∨ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b32 : v 32 := u12x0 (d3154 v h) (neg2 b49) (neg2 b47) b6 (neg2 b13) b66 b62 (neg2 b89) b33 (neg2 b92) b63 (neg2 b8)
  have b29 : ¬ v 29 := u3x2 (d1815 v h) (neg2 b8) (neg2 b32)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b70 : ¬ v 70 := u4x2 h.g5.c934 b29 b33 b62
  have b34 : v 34 := u4x2 h.g5.c937 b29 b33 b62
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b12 : ¬ v 12 := u4x1 h.g0.c206 (neg2 b8) (neg2 b32) (neg2 b34)
  have b20 : ¬ v 20 := u4x1 h.g1.c311 (neg2 b18) (neg2 b32) (neg2 b34)
  have b31 : v 31 := u3x2 h.g7.c1416 (neg2 b89) (neg2 b71)
  have b14 : v 14 := u3x0 (d1863 v h) b12 b6
  exact u15x15 (d3050 v h) (neg2 b14) b66 (neg2 b49) b20 (neg2 b32) (neg2 b31) (neg2 b47) (neg2 b18) (neg2 b89) b63 b61 (neg2 b92) (neg2 b13) b62 b48

theorem d3156 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 13 ∨ v 7 ∨ v 66 ∨ v 62 ∨ ¬ v 89 ∨ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b5 : ¬ v 5 := u11x0 (d3153 v h) b6 (neg2 b13) b7 b66 b62 (neg2 b89) b33 (neg2 b92) b63 b48
  have b47 : v 47 := u9x0 (d3048 v h) b33 (neg2 b89) b5 b63 b61 (neg2 b92) (neg2 b13) b48
  have b49 : ¬ v 49 := u12x0 (d3155 v h) (neg2 b47) b6 (neg2 b13) b66 b62 (neg2 b89) b33 (neg2 b92) b63 (neg2 b8) b48
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b71 : ¬ v 71 := u5x0 (d1598 v h) (neg2 b45) (neg2 b89) (neg2 b46) (neg2 b92)
  have b19 : ¬ v 19 := u4x1 h.g1.c352 (neg2 b18) (neg2 b46) (neg2 b47)
  have b30 : v 30 := u4x0 (d2979 v h) b71 b61 b33
  have b64 : ¬ v 64 := u4x2 h.g4.c773 b15 b19 (neg2 b65)
  have b35 : ¬ v 35 := u3x2 (d1782 v h) (neg2 b13) (neg2 b30)
  have b31 : v 31 := u4x0 h.g5.c969 b63 b64 b35
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b32 : ¬ v 32 := u4x1 h.g2.c495 (neg2 b31) (neg2 b45) (neg2 b46)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  exact u5x5 (d3041 v h) b32 b35 b69 b66 (neg2 b92)

theorem d3159 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 6 ∨ v 62 ∨ ¬ v 89 ∨ v 33 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b29 : ¬ v 29 := u3x2 (d1815 v h) (neg2 b8) (neg2 b32)
  have b31 : ¬ v 31 := u4x2 h.g0.c201 (neg2 b6) (neg2 b8) (neg2 b32)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b70 : ¬ v 70 := u4x2 h.g5.c934 b29 b33 b62
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d3161 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 6 ∨ v 66 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  exact u6x6 (d2450 v h) (neg2 b6) b49 (neg2 b45) (neg2 b92) b66 (neg2 b8)

theorem d3162 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 32 ∨ ¬ v 6 ∨ v 7 ∨ v 66 ∨ v 62 ∨ ¬ v 89 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  have b74 : ¬ v 74 := u5x0 (d1946 v h) (neg2 b92) (neg2 b89) (neg2 b8) (neg2 b6)
  have b69 : v 69 := u5x2 (d3041 v h) b32 b35 b66 (neg2 b92)
  have b67 : v 67 := u4x2 h.g5.c996 b32 b66 b35
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b26 : v 26 := u4x1 h.g4.c853 b22 (neg2 b67) b62
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b72 : ¬ v 72 := u3x0 (d2150 v h) (neg2 b30) (neg2 b29)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b54 : v 54 := u8x1 (d3115 v h) b50 (neg2 b6) (neg2 b89) b7 b62 (neg2 b92) (neg2 b8)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b42 : v 42 := u8x0 (d3122 v h) (neg2 b73) b72 (neg2 b6) b66 (neg2 b92) b63 (neg2 b8)
  have b36 : ¬ v 36 := u4x0 h.g3.c531 (neg2 b42) (neg2 b43) (neg2 b49)
  have b40 : ¬ v 40 := u8x1 (d3148 v h) (neg2 b54) (neg2 b42) b78 (neg2 b26) (neg2 b24) (neg2 b89) b63
  exact u4x4 h.g5.c1042 b36 b40 (neg2 b73) b62

theorem d3163 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 49 ∨ ¬ v 6 ∨ ¬ v 13 ∨ v 7 ∨ v 66 ∨ v 62 ∨ ¬ v 89 ∨ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b32 : ¬ v 32 := u6x0 (d3159 v h) (neg2 b6) b62 (neg2 b89) b33 (neg2 b8)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b35 : v 35 := u12x0 (d3162 v h) (neg2 b43) (neg2 b49) b32 (neg2 b6) b7 b66 b62 (neg2 b89) (neg2 b92) b63 (neg2 b8)
  have b30 : ¬ v 30 := u3x1 (d1782 v h) (neg2 b13) (neg2 b35)
  have b29 : ¬ v 29 := u4x0 h.g2.c489 (neg2 b35) (neg2 b43) (neg2 b49)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b70 : ¬ v 70 := u4x2 h.g5.c934 b29 b33 b62
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d3164 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 7 ∨ v 48 ∨ v 66 ∨ v 62 ∨ ¬ v 89 ∨ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b6 : v 6 := u11x0 (d3156 v h) (neg2 b13) b7 b66 b62 (neg2 b89) b33 (neg2 b92) b63 (neg2 b8) b48
  have b32 : ¬ v 32 := u6x0 (d3159 v h) (neg2 b6) b62 (neg2 b89) b33 (neg2 b8)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b49 : v 49 := u7x0 (d3161 v h) (neg2 b6) b66 (neg2 b92) b63 (neg2 b8) b48
  have b43 : ¬ v 43 := u12x0 (d3163 v h) (neg2 b49) (neg2 b6) (neg2 b13) b7 b66 b62 (neg2 b89) b33 (neg2 b92) b63 (neg2 b8)
  have b47 : v 47 := u4x1 h.g6.c1153 b43 b48 b62
  have b35 : v 35 := u11x1 (d3127 v h) b32 (neg2 b47) (neg2 b49) (neg2 b6) (neg2 b89) b66 b62 (neg2 b92) b63 (neg2 b8)
  have b30 : ¬ v 30 := u3x1 (d1782 v h) (neg2 b13) (neg2 b35)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b29 : v 29 := u4x0 h.g5.c934 b33 (neg2 b70) b62
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b52 : v 52 := u7x0 (d2096 v h) (neg2 b49) b63 (neg2 b47) b62 (neg2 b89) b50
  have b54 : v 54 := u8x1 (d3115 v h) b50 (neg2 b6) (neg2 b89) b7 b62 (neg2 b92) (neg2 b8)
  have b53 : ¬ v 53 := u4x3 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b52)
  have b56 : ¬ v 56 := u4x3 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b54)
  exact u5x5 (d2415 v h) b53 b56 b78 b66 (neg2 b92)

theorem d3165 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 89 ∨ ¬ v 92 ∨ v 63 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : ¬ v 62 := u6x0 (d3142 v h) (neg2 b89) (neg2 b92) b63 b48 (neg2 b60)
  have b33 : ¬ v 33 := u5x0 (d3138 v h) (neg2 b92) b63 b48 (neg2 b60)
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b7 : ¬ v 7 := u7x0 (d3151 v h) b66 (neg2 b89) (neg2 b92) b63 b48 (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  exact u10x10 (d3164 v h) (neg2 b13) b7 b48 b66 b62 (neg2 b89) b33 (neg2 b92) b63 (neg2 b8)

theorem d3166 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 32 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 18 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b20 : ¬ v 20 := u4x1 h.g1.c311 (neg2 b18) (neg2 b32) (neg2 b34)
  have b19 : v 19 := u4x1 h.g4.c775 b15 b20 b62
  have b36 : ¬ v 36 := u3x0 (d1821 v h) (neg2 b39) (neg2 b8)
  have b40 : ¬ v 40 := u4x3 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39)
  have b41 : ¬ v 41 := u4x3 h.g2.c479 (neg2 b32) (neg2 b34) (neg2 b39)
  exact u4x4 h.g5.c1045 b36 b40 b41 b62

theorem d3167 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 39 ∨ ¬ v 14 ∨ ¬ v 32 ∨ ¬ v 31 ∨ ¬ v 47 ∨ v 78 ∨ v 72 ∨ ¬ v 22 ∨ v 62 ∨ ¬ v 89 ∨ ¬ v 92 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b52 : v 52 := u8x0 (d2975 v h) b78 (neg2 b14) (neg2 b49) (neg2 b47) (neg2 b89) b63 b62
  exact u13x13 (d3052 v h) b39 (neg2 b52) b72 (neg2 b22) (neg2 b14) (neg2 b49) (neg2 b32) (neg2 b31) (neg2 b47) (neg2 b24) b63 (neg2 b92) b62

theorem d3168 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 92 ∨ v 63 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : ¬ v 33 := u5x0 (d3138 v h) (neg2 b92) b63 b48 (neg2 b60)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b62 : ¬ v 62 := u6x0 (d3142 v h) (neg2 b89) (neg2 b92) b63 b48 (neg2 b60)
  have b66 : v 66 := u6x0 (d3165 v h) (neg2 b89) (neg2 b92) b63 b48 (neg2 b60)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b61 : ¬ v 61 := u4x2 (d3135 v h) (neg2 b89) (neg2 b22) (neg2 b68)
  have b6 : ¬ v 6 := u3x2 (d1808 v h) (neg2 b22) (neg2 b24)
  have b5 : ¬ v 5 := u3x1 (d1772 v h) (neg2 b23) (neg2 b24)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b70 : ¬ v 70 := u4x2 h.g5.c934 b29 b33 b62
  have b34 : v 34 := u4x2 h.g5.c937 b29 b33 b62
  have b47 : v 47 := u5x0 (d3108 v h) (neg2 b66) b61 b62 b48
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b31 : v 31 := u3x2 h.g7.c1416 (neg2 b89) (neg2 b71)
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b12 : ¬ v 12 := u4x1 h.g0.c206 (neg2 b8) (neg2 b32) (neg2 b34)
  have b14 : v 14 := u3x0 (d1863 v h) b12 b6
  have b7 : ¬ v 7 := u4x0 h.g0.c18 (neg2 b13) (neg2 b8) (neg2 b14)
  have b39 : ¬ v 39 := u6x0 (d3166 v h) (neg2 b32) (neg2 b34) b62 (neg2 b18) (neg2 b8)
  have b49 : ¬ v 49 := u13x0 (d3167 v h) b39 (neg2 b14) (neg2 b32) (neg2 b31) (neg2 b47) b78 b72 (neg2 b22) b62 (neg2 b89) (neg2 b92) b63
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b52 : ¬ v 52 := u9x0 (d3054 v h) (neg2 b22) (neg2 b45) (neg2 b32) (neg2 b34) (neg2 b47) (neg2 b24) (neg2 b92) b7
  exact u13x13 (d3055 v h) b39 b52 (neg2 b14) b78 b72 (neg2 b45) (neg2 b47) (neg2 b89) b63 b61 (neg2 b92) (neg2 b13) b62

theorem d3169 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 66 ∨ ¬ v 5 ∨ ¬ v 88 ∨ v 33 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b61 : ¬ v 61 := u8x3 (d3111 v h) (neg2 b7) (neg2 b5) b66 (neg2 b92) b63 (neg2 b8) b48
  have b32 : ¬ v 32 := u6x0 (d3141 v h) b61 b6 (neg2 b7) (neg2 b5) b33
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b12 : ¬ v 12 := u10x3 (d3091 v h) b32 b66 (neg2 b88) (neg2 b7) (neg2 b5) (neg2 b92) b63 (neg2 b8) b48
  have b78 : v 78 := u10x0 (d3090 v h) b71 b66 (neg2 b88) (neg2 b7) (neg2 b5) (neg2 b92) b63 (neg2 b8) b48
  have b14 : v 14 := u3x0 (d1863 v h) b12 b6
  exact u7x7 (d2289 v h) (neg2 b78) (neg2 b92) (neg2 b14) (neg2 b8) (neg2 b5) (neg2 b7) (neg2 b88)

theorem d3170 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 67 ∨ ¬ v 13 ∨ v 66 ∨ ¬ v 5 ∨ ¬ v 88 ∨ v 33 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : v 69 := u7x5 (d2277 v h) b32 (neg2 b92) (neg2 b13) (neg2 b5) (neg2 b88) b66
  have b35 : v 35 := u4x3 h.g5.c1014 b32 b33 b67
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  exact u3x3 (d1782 v h) (neg2 b13) (neg2 b30) (neg2 b35)

theorem d3171 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 92 ∨ v 63 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u5x0 (d3168 v h) (neg2 b92) b63 b48 (neg2 b60)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b5 : v 5 := u3x2 h.g7.c1405 (neg2 b88) (neg2 b60)
  have b33 : ¬ v 33 := u5x0 (d3138 v h) (neg2 b92) b63 b48 (neg2 b60)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b7 : ¬ v 7 := u9x0 (d3169 v h) b66 (neg2 b5) (neg2 b88) b33 (neg2 b92) b63 (neg2 b8) b48
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b44 : ¬ v 44 := u5x0 (d3018 v h) (neg2 b5) b63 (neg2 b13) b48
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b45 : v 45 := u5x0 (d2903 v h) b75 (neg2 b88) b63 b48
  have b49 : ¬ v 49 := u4x3 h.g0.c120 (neg2 b5) (neg2 b13) (neg2 b45)
  have b6 : ¬ v 6 := u6x0 (d2450 v h) b49 (neg2 b45) (neg2 b92) b66 (neg2 b8)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b24 : ¬ v 24 := u6x4 (d1596 v h) b59 b49 (neg2 b5) (neg2 b45) (neg2 b68)
  have b67 : ¬ v 67 := u4x2 h.g4.c890 b24 b63 (neg2 b68)
  have b32 : v 32 := u8x0 (d3170 v h) b67 (neg2 b13) b66 (neg2 b5) (neg2 b88) b33 (neg2 b92)
  have b29 : ¬ v 29 := u3x2 (d1815 v h) (neg2 b8) (neg2 b32)
  have b34 : v 34 := u4x2 h.g5.c937 b29 b33 b62
  have b12 : ¬ v 12 := u4x1 h.g0.c206 (neg2 b8) (neg2 b32) (neg2 b34)
  have b14 : v 14 := u3x0 (d1863 v h) b12 b6
  have b65 : v 65 := u3x1 (d1861 v h) b12 b6
  have b39 : v 39 := u8x0 (d1631 v h) (neg2 b13) (neg2 b14) b67 (neg2 b5) (neg2 b88) (neg2 b92) b66
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  exact u6x6 (d3166 v h) (neg2 b39) (neg2 b32) (neg2 b34) b62 (neg2 b18) (neg2 b8)

theorem d3172 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 11 ∨ v 12 ∨ v 69 ∨ ¬ v 88 ∨ v 33 ∨ ¬ v 92 ∨ ¬ v 8 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b5 : v 5 := u3x2 h.g7.c1405 (neg2 b88) (neg2 b60)
  have b7 : v 7 := u3x2 (d1850 v h) (neg2 b60) (neg2 b62)
  have b6 : ¬ v 6 := u4x3 (d1740 v h) (neg2 b62) b11 (neg2 b8)
  have b61 : ¬ v 61 := u5x0 (d2308 v h) (neg2 b5) (neg2 b7) b12 (neg2 b92)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b32 : ¬ v 32 := u6x0 (d3141 v h) b61 b6 (neg2 b7) (neg2 b5) b33
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d3173 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 6 ∨ ¬ v 32 ∨ ¬ v 34 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b39 : v 39 := u3x2 h.g8.c1442 (neg2 b92) (neg2 b74)
  have b38 : ¬ v 38 := u4x2 h.g0.c222 (neg2 b6) (neg2 b8) (neg2 b39)
  have b41 : ¬ v 41 := u4x3 h.g2.c479 (neg2 b32) (neg2 b34) (neg2 b39)
  exact u4x4 h.g5.c1082 b38 b63 b41 (neg2 b74)

theorem d3174 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 63 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b33 : ¬ v 33 := u5x0 (d3138 v h) (neg2 b92) b63 b48 (neg2 b60)
  have b89 : ¬ v 89 := u5x0 (d3168 v h) (neg2 b92) b63 b48 (neg2 b60)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b5 : v 5 := u3x2 h.g7.c1405 (neg2 b88) (neg2 b60)
  have b66 : v 66 := u5x0 (d3171 v h) (neg2 b92) b63 b48 (neg2 b60)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b27 : v 27 := u4x2 h.g5.c902 b24 (neg2 b66) (neg2 b68)
  have b12 : ¬ v 12 := u3x2 (d1811 v h) (neg2 b27) (neg2 b22)
  have b11 : ¬ v 11 := u3x1 (d1775 v h) (neg2 b27) (neg2 b23)
  have b62 : ¬ v 62 := u9x0 (d3172 v h) b11 b12 b69 (neg2 b88) b33 (neg2 b92) (neg2 b8) (neg2 b60)
  have b70 : ¬ v 70 := u4x2 h.g5.c934 b29 b33 b62
  have b34 : v 34 := u4x2 h.g5.c937 b29 b33 b62
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b30 : ¬ v 30 := u4x2 h.g1.c388 (neg2 b23) (neg2 b27) (neg2 b34)
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b59 : v 59 := u4x2 h.g5.c959 b30 b33 (neg2 b71)
  have b6 : v 6 := u3x2 h.g7.c1406 (neg2 b88) (neg2 b59)
  have b13 : v 13 := u4x0 (d2561 v h) (neg2 b6) (neg2 b8) b11
  have b44 : ¬ v 44 := u5x0 (d3018 v h) (neg2 b5) b63 (neg2 b13) b48
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b45 : v 45 := u5x0 (d2903 v h) b75 (neg2 b88) b63 b48
  have b49 : ¬ v 49 := u4x3 h.g0.c120 (neg2 b5) (neg2 b13) (neg2 b45)
  have b47 : v 47 := u4x1 h.g6.c1182 b44 b48 b49
  have b74 : ¬ v 74 := u7x0 (d3173 v h) (neg2 b6) (neg2 b32) (neg2 b34) (neg2 b92) b63 (neg2 b8)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b38 : v 38 := u3x2 h.g7.c1409 (neg2 b88) (neg2 b73)
  have b37 : ¬ v 37 := u3x0 (d1784 v h) (neg2 b38) (neg2 b5)
  have b42 : ¬ v 42 := u4x3 h.g0.c99 (neg2 b5) (neg2 b13) (neg2 b38)
  have b40 : ¬ v 40 := u4x1 h.g3.c538 (neg2 b38) (neg2 b45) (neg2 b47)
  exact u4x4 h.g5.c1071 b37 b40 (neg2 b73) b42

theorem d3175 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 70 ∨ ¬ v 89 ∨ ¬ v 91 ∨ v 66 ∨ ¬ v 33 ∨ v 63 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u5x2 (d2163 v h) b46 (neg2 b91) b48 b66
  have b31 : ¬ v 31 := u7x4 (d2884 v h) b46 b66 (neg2 b33) (neg2 b91) b63 b48
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d3176 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 65 ∨ ¬ v 49 ∨ ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 91 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b14 : ¬ v 14 := u4x1 h.g1.c249 (neg2 b8) (neg2 b46) (neg2 b49)
  have b64 : v 64 := u3x1 (d1857 v h) b14 b6
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  exact u7x7 (d2301 v h) (neg2 b46) b6 (neg2 b5) (neg2 b65) (neg2 b18) (neg2 b7) b59

theorem d3177 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 91 ∨ v 66 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b49 : v 49 := u6x1 (d2608 v h) b48 b63 (neg2 b7) (neg2 b5) b66
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b46 : ¬ v 46 := u7x0 (d3176 v h) (neg2 b65) (neg2 b49) (neg2 b5) (neg2 b7) (neg2 b91) (neg2 b8)
  have b75 : v 75 := u5x2 (d2163 v h) b46 (neg2 b91) b48 b66
  have b31 : ¬ v 31 := u7x4 (d2884 v h) b46 b66 (neg2 b33) (neg2 b91) b63 b48
  have b68 : v 68 := u4x3 h.g6.c1216 b46 b66 b48
  have b70 : v 70 := u8x1 (d3175 v h) b46 (neg2 b89) (neg2 b91) b66 (neg2 b33) b63 b48
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b52 : v 52 := u7x0 (d2872 v h) b78 (neg2 b32) (neg2 b35) (neg2 b91) (neg2 b89) b63
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  exact u6x6 (d2292 v h) (neg2 b52) (neg2 b26) b61 (neg2 b24) (neg2 b5) b59

theorem d3178 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 66 ∨ ¬ v 33 ∨ v 63 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b92 : ¬ v 92 := u4x0 (d3174 v h) b63 b48 (neg2 b60)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b7 : v 7 := u3x2 h.g8.c1430 (neg2 b91) (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b5 : v 5 := u3x0 (d1841 v h) (neg2 b62) (neg2 b60)
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b89 : ¬ v 89 := u9x0 (d3177 v h) (neg2 b5) (neg2 b7) (neg2 b91) b66 (neg2 b33) b63 (neg2 b8) b48
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b75 : v 75 := u7x0 (d2916 v h) (neg2 b88) (neg2 b91) b63 (neg2 b7) (neg2 b5) b48
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b45 : ¬ v 45 := u2x0 (d2531 v h) (neg2 b75)
  have b65 : v 65 := u4x3 h.g6.c1198 b45 (neg2 b75) b48
  have b31 : v 31 := u11x6 (d2866 v h) (neg2 b75) (neg2 b88) b66 b59 (neg2 b91) (neg2 b33) b63 (neg2 b62) b48 (neg2 b60)
  have b46 : ¬ v 46 := u7x0 (d2301 v h) b6 (neg2 b5) (neg2 b65) (neg2 b18) (neg2 b7) b59
  exact u7x7 (d2884 v h) b46 b66 (neg2 b33) (neg2 b91) (neg2 b31) b63 b48

theorem d3179 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 14 ∨ ¬ v 89 ∨ v 62 ∨ ¬ v 7 ∨ ¬ v 91 ∨ v 66 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b64 : v 64 := u3x1 (d1857 v h) b14 b6
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  have b12 : v 12 := u4x2 h.g4.c705 b6 b63 b14
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b20 : ¬ v 20 := u4x3 h.g0.c164 (neg2 b8) (neg2 b12) (neg2 b18)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b32 : ¬ v 32 := u6x1 (d2861 v h) (neg2 b18) (neg2 b65) b59 (neg2 b33) (neg2 b7)
  have b19 : v 19 := u4x1 h.g4.c775 b15 b20 b62
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b46 : v 46 := u8x0 (d3175 v h) b70 (neg2 b89) (neg2 b91) b66 (neg2 b33) b63 b48
  have b43 : ¬ v 43 := u3x0 (d1827 v h) (neg2 b46) (neg2 b8)
  have b47 : ¬ v 47 := u4x3 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b46)
  exact u4x4 h.g6.c1153 b43 b47 b48 b62

theorem d3180 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 66 ∨ ¬ v 33 ∨ v 63 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : ¬ v 62 := u6x0 (d3178 v h) b66 (neg2 b33) b63 b48 (neg2 b60)
  have b92 : ¬ v 92 := u4x0 (d3174 v h) b63 b48 (neg2 b60)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b7 : v 7 := u3x2 h.g8.c1430 (neg2 b91) (neg2 b60)
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b5 : ¬ v 5 := u9x1 (d3177 v h) (neg2 b89) (neg2 b7) (neg2 b91) b66 (neg2 b33) b63 (neg2 b8) b48
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8)
  have b6 : v 6 := u11x0 (d3179 v h) b14 (neg2 b89) b62 (neg2 b7) (neg2 b91) b66 (neg2 b33) b63 (neg2 b8) b48
  have b32 : ¬ v 32 := u7x0 (d3146 v h) (neg2 b6) (neg2 b13) (neg2 b7) (neg2 b89) b63 (neg2 b8)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b46 : v 46 := u8x0 (d3175 v h) b70 (neg2 b89) (neg2 b91) b66 (neg2 b33) b63 b48
  have b45 : ¬ v 45 := u4x2 h.g1.c243 (neg2 b6) (neg2 b8) (neg2 b46)
  have b49 : ¬ v 49 := u4x3 h.g0.c123 (neg2 b7) (neg2 b13) (neg2 b46)
  exact u4x4 h.g6.c1191 b45 b63 b48 b49

theorem d3181 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 33 ∨ v 63 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u4x0 (d3174 v h) b63 b48 (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b7 : v 7 := u3x2 h.g8.c1430 (neg2 b91) (neg2 b60)
  have b89 : ¬ v 89 := u6x0 (d3180 v h) b66 (neg2 b33) b63 b48 (neg2 b60)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b5 : v 5 := u3x2 h.g7.c1405 (neg2 b88) (neg2 b60)
  have b6 : ¬ v 6 := u5x3 (d1724 v h) (neg2 b60) (neg2 b8) (neg2 b88) (neg2 b91)
  have b75 : v 75 := u7x0 (d2916 v h) (neg2 b88) (neg2 b91) b63 (neg2 b7) (neg2 b5) b48
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b45 : ¬ v 45 := u2x0 (d2531 v h) (neg2 b75)
  have b65 : v 65 := u4x3 h.g6.c1198 b45 (neg2 b75) b48
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b34 : ¬ v 34 := u11x1 (d2957 v h) (neg2 b88) b66 b59 (neg2 b91) (neg2 b33) (neg2 b5) b63 (neg2 b7) b48 (neg2 b60)
  have b32 : ¬ v 32 := u6x1 (d2861 v h) (neg2 b18) (neg2 b65) b59 (neg2 b33) (neg2 b7)
  have b71 : ¬ v 71 := u4x3 h.g5.c1001 b32 b66 b34
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d3182 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 68 ∨ ¬ v 7 ∨ v 61 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  have b46 : v 46 := u4x0 h.g6.c1234 b47 b48 b68
  exact u3x3 (d1791 v h) (neg2 b44) (neg2 b7) (neg2 b46)

theorem d3183 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 54 ∨ ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 89 ∨ ¬ v 66 ∨ v 63 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b28 : ¬ v 28 := u3x0 (d1812 v h) (neg2 b14) (neg2 b22)
  have b67 : ¬ v 67 := u4x2 h.g4.c891 b24 b63 b28
  have b53 : v 53 := u4x0 h.g7.c1336 b54 b67 b68
  have b56 : ¬ v 56 := u4x3 h.g1.c270 (neg2 b8) (neg2 b14) (neg2 b53)
  have b52 : ¬ v 52 := u4x2 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b53)
  exact u5x5 (d2004 v h) b52 b56 (neg2 b89) b63 b78

theorem d3184 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 5 ∨ ¬ v 7 ∨ v 6 ∨ ¬ v 89 ∨ ¬ v 66 ∨ v 63 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b14 : ¬ v 14 := u8x0 (d3183 v h) b54 (neg2 b5) (neg2 b7) (neg2 b89) (neg2 b66) b63 (neg2 b8)
  have b12 : v 12 := u4x2 h.g4.c705 b6 b63 b14
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  have b27 : ¬ v 27 := u3x0 (d1811 v h) (neg2 b22) (neg2 b12)
  have b51 : v 51 := u4x0 h.g6.c1282 b54 b59 b61
  have b28 : v 28 := u4x3 h.g4.c894 b24 b63 b27
  have b52 : ¬ v 52 := u3x1 (d1796 v h) (neg2 b5) (neg2 b51)
  have b56 : ¬ v 56 := u4x3 h.g2.c452 (neg2 b23) (neg2 b28) (neg2 b51)
  exact u5x5 (d2004 v h) b52 b56 (neg2 b89) b63 b78

theorem d3185 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 54 ∨ ¬ v 47 ∨ ¬ v 89 ∨ v 69 ∨ v 78 ∨ ¬ v 33 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b31 : ¬ v 31 := u8x2 (d2974 v h) (neg2 b54) b78 (neg2 b33) (neg2 b49) (neg2 b47) (neg2 b89) b63
  exact u5x5 (d1998 v h) b31 (neg2 b89) b35 b69 b63

theorem d3186 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 7 ∨ v 6 ∨ ¬ v 89 ∨ ¬ v 66 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b47 : v 47 := u5x0 (d3182 v h) b68 (neg2 b7) b61 b48
  have b54 : v 54 := u8x0 (d3184 v h) (neg2 b5) (neg2 b7) b6 (neg2 b89) (neg2 b66) b63 (neg2 b8)
  have b49 : ¬ v 49 := u8x0 (d3185 v h) (neg2 b54) (neg2 b47) (neg2 b89) b69 b78 (neg2 b33) b63
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b35 : ¬ v 35 := u8x5 (d2008 v h) (neg2 b54) (neg2 b45) (neg2 b47) (neg2 b33) (neg2 b89) b63 b78
  exact u5x5 (d1998 v h) b31 (neg2 b89) b35 b69 b63

theorem d3187 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 24 ∨ v 59 ∨ v 61 ∨ ¬ v 89 ∨ ¬ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b51 : v 51 := u4x0 h.g6.c1282 b54 b59 b61
  have b50 : v 50 := u7x6 (d2010 v h) b54 b61 (neg2 b89) (neg2 b24) b59 (neg2 b23)
  exact u3x3 (d2269 v h) (neg2 b66) (neg2 b50) (neg2 b51)

theorem d3188 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 6 ∨ ¬ v 89 ∨ ¬ v 33 ∨ v 63 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b66 : v 66 := u5x0 (d3181 v h) (neg2 b33) b63 b48 (neg2 b60)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b5 : ¬ v 5 := u9x0 (d3186 v h) (neg2 b7) b6 (neg2 b89) (neg2 b66) (neg2 b33) b63 (neg2 b8) b48
  have b62 : ¬ v 62 := u3x1 (d1841 v h) b5 (neg2 b60)
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b47 : v 47 := u5x0 (d3108 v h) (neg2 b66) b61 b62 b48
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8)
  have b28 : ¬ v 28 := u3x0 (d1776 v h) (neg2 b13) (neg2 b23)
  have b12 : v 12 := u4x2 h.g4.c705 b6 b63 b14
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  have b27 : ¬ v 27 := u3x0 (d1811 v h) (neg2 b22) (neg2 b12)
  have b24 : v 24 := u4x0 h.g4.c894 b63 b27 b28
  have b54 : v 54 := u6x0 (d3187 v h) (neg2 b24) b59 b61 (neg2 b89) (neg2 b66)
  have b49 : ¬ v 49 := u8x0 (d3185 v h) (neg2 b54) (neg2 b47) (neg2 b89) b69 b78 (neg2 b33) b63
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b35 : ¬ v 35 := u8x5 (d2008 v h) (neg2 b54) (neg2 b45) (neg2 b47) (neg2 b33) (neg2 b89) b63 b78
  exact u5x5 (d1998 v h) b31 (neg2 b89) b35 b69 b63

theorem d3189 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 92 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b90 : ¬ v 90 := u2x0 (d1887 v h) b7
  have b91 : ¬ v 91 := u3x0 h.g8.c1430 (neg2 b60) b7
  exact u3x3 h.g7.c1420 b90 b91 b92

theorem d3190 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 67 ∨ v 68 ∨ v 62 ∨ ¬ v 7 ∨ ¬ v 8 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b53 : ¬ v 53 := u6x4 (d2460 v h) b54 (neg2 b7) (neg2 b60) b62 (neg2 b8)
  exact u4x4 h.g7.c1336 b53 b54 b67 b68

theorem d3191 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 33 ∨ v 63 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b66 : v 66 := u5x0 (d3181 v h) (neg2 b33) b63 b48 (neg2 b60)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b92 : ¬ v 92 := u4x0 (d3174 v h) b63 b48 (neg2 b60)
  have b7 : v 7 := u3x0 (d3189 v h) b92 (neg2 b60)
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b6 : v 6 := u7x1 (d3188 v h) (neg2 b7) (neg2 b89) (neg2 b33) b63 b48 (neg2 b60)
  have b5 : ¬ v 5 := u4x0 h.g0.c12 (neg2 b7) (neg2 b6) (neg2 b8)
  have b24 : ¬ v 24 := u3x1 (d1808 v h) (neg2 b22) (neg2 b6)
  have b62 : ¬ v 62 := u3x1 (d1841 v h) b5 (neg2 b60)
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b28 : ¬ v 28 := u3x0 (d1776 v h) (neg2 b13) (neg2 b23)
  have b67 : ¬ v 67 := u4x2 h.g4.c891 b24 b63 b28
  have b47 : v 47 := u7x0 (d2006 v h) b68 b62 (neg2 b89) (neg2 b8) b67 (neg2 b6)
  have b54 : v 54 := u7x0 (d3190 v h) b67 b68 b62 (neg2 b7) (neg2 b8) (neg2 b60)
  have b49 : ¬ v 49 := u8x0 (d3185 v h) (neg2 b54) (neg2 b47) (neg2 b89) b69 b78 (neg2 b33) b63
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b35 : ¬ v 35 := u8x5 (d2008 v h) (neg2 b54) (neg2 b45) (neg2 b47) (neg2 b33) (neg2 b89) b63 b78
  exact u5x5 (d1998 v h) b31 (neg2 b89) b35 b69 b63

theorem d3192 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 90 ∨ ¬ v 5 ∨ ¬ v 88 ∨ ¬ v 7 ∨ v 63 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b45 : ¬ v 45 := u3x2 (d1790 v h) (neg2 b44) (neg2 b5)
  have b46 : ¬ v 46 := u3x2 (d1791 v h) (neg2 b44) (neg2 b7)
  have b75 : v 75 := u5x1 (d2903 v h) b45 (neg2 b88) b63 b48
  exact u3x3 h.g8.c1427 (neg2 b90) (neg2 b75) b46

theorem d3193 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 46 ∨ v 44 ∨ v 24 ∨ v 6 ∨ ¬ v 22 ∨ v 63 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b61 : v 61 := u4x3 h.g6.c1180 b44 b47 b48
  have b68 : v 68 := u4x3 h.g6.c1234 b46 b47 b48
  have b12 : v 12 := u3x1 (d1862 v h) (neg2 b61) b6
  have b27 : v 27 := u4x2 h.g4.c893 b24 b63 (neg2 b68)
  exact u3x3 (d1811 v h) (neg2 b27) (neg2 b22) (neg2 b12)

theorem d3194 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 49 ∨ ¬ v 34 ∨ ¬ v 47 ∨ ¬ v 45 ∨ ¬ v 33 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b56 : ¬ v 56 := u4x3 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b54)
  have b52 : ¬ v 52 := u4x2 h.g3.c580 (neg2 b45) (neg2 b47) (neg2 b54)
  have b55 : ¬ v 55 := u4x3 h.g3.c523 (neg2 b33) (neg2 b34) (neg2 b54)
  exact u4x4 h.g7.c1299 b52 b63 b55 b56

theorem d3195 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 54 ∨ v 67 ∨ v 59 ∨ ¬ v 5 ∨ v 89 ∨ ¬ v 66 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b80 : v 80 := u6x1 (d2380 v h) (neg2 b66) b89 b61 (neg2 b5) b54
  have b51 : v 51 := u4x0 h.g6.c1282 b54 b59 b61
  have b53 : v 53 := u4x0 h.g7.c1337 b54 b67 (neg2 b80)
  exact u3x3 (d1797 v h) (neg2 b51) (neg2 b7) (neg2 b53)

theorem d3196 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 47 ∨ ¬ v 45 ∨ v 6 ∨ ¬ v 5 ∨ v 89 ∨ ¬ v 66 ∨ ¬ v 33 ∨ ¬ v 7 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b34 : v 34 := u4x2 h.g5.c974 b31 b63 (neg2 b71)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b67 : ¬ v 67 := u3x1 h.g7.c1407 (neg2 b88) b24
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b54 : ¬ v 54 := u7x0 (d3194 v h) (neg2 b49) (neg2 b34) (neg2 b47) (neg2 b45) (neg2 b33) b63
  have b61 : v 61 := u8x0 (d3195 v h) b54 b67 b59 (neg2 b5) b89 (neg2 b66) (neg2 b7)
  have b12 : v 12 := u3x1 (d1862 v h) (neg2 b61) b6
  have b27 : ¬ v 27 := u3x0 (d1811 v h) (neg2 b22) (neg2 b12)
  have b10 : ¬ v 10 := u4x0 h.g0.c208 (neg2 b12) (neg2 b33) (neg2 b34)
  have b28 : v 28 := u4x3 h.g4.c894 b24 b63 b27
  have b26 : ¬ v 26 := u4x0 h.g2.c440 (neg2 b28) (neg2 b47) (neg2 b49)
  exact u11x11 (d2020 v h) (neg2 b28) b54 (neg2 b88) b26 b10 b24 b6 b63 (neg2 b23) (neg2 b22) b78

theorem d3197 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 34 ∨ ¬ v 47 ∨ ¬ v 45 ∨ ¬ v 88 ∨ v 78 ∨ ¬ v 33 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b52 : ¬ v 52 := u4x2 h.g3.c580 (neg2 b45) (neg2 b47) (neg2 b54)
  have b55 : ¬ v 55 := u4x3 h.g3.c523 (neg2 b33) (neg2 b34) (neg2 b54)
  exact u5x5 (d1990 v h) b52 (neg2 b88) b55 b63 b78

theorem d3198 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 63 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u4x0 (d3174 v h) b63 b48 (neg2 b60)
  have b7 : v 7 := u3x0 (d3189 v h) b92 (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b66 : v 66 := u5x0 (d3181 v h) (neg2 b33) b63 b48 (neg2 b60)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b89 : ¬ v 89 := u5x0 (d3191 v h) (neg2 b33) b63 b48 (neg2 b60)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b5 : v 5 := u3x2 h.g7.c1405 (neg2 b88) (neg2 b60)
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b67 : ¬ v 67 := u3x1 h.g7.c1407 (neg2 b88) b24
  have b91 : ¬ v 91 := u2x0 h.g8.c1429 b67
  have b90 : v 90 := u3x0 h.g7.c1420 b91 b92
  have b44 : ¬ v 44 := u7x0 (d3192 v h) (neg2 b90) (neg2 b5) (neg2 b88) (neg2 b7) b63 b48
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b45 : v 45 := u5x0 (d2903 v h) b75 (neg2 b88) b63 b48
  have b46 : ¬ v 46 := u4x3 h.g0.c117 (neg2 b5) (neg2 b7) (neg2 b45)
  have b47 : v 47 := u8x0 (d3193 v h) b46 b44 b24 b6 (neg2 b22) b63 b48
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b34 : v 34 := u4x2 h.g5.c974 b31 b63 (neg2 b71)
  have b54 : ¬ v 54 := u8x0 (d3197 v h) (neg2 b34) (neg2 b47) (neg2 b45) (neg2 b88) b78 (neg2 b33) b63
  have b61 : v 61 := u8x0 (d3195 v h) b54 b67 b59 (neg2 b5) b89 (neg2 b66) (neg2 b7)
  have b12 : v 12 := u3x1 (d1862 v h) (neg2 b61) b6
  have b27 : ¬ v 27 := u3x0 (d1811 v h) (neg2 b22) (neg2 b12)
  have b68 : ¬ v 68 := u4x3 h.g5.c902 b24 (neg2 b66) b27
  have b53 : v 53 := u4x0 h.g7.c1336 b54 b67 b68
  have b52 : ¬ v 52 := u4x2 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b53)
  have b55 : ¬ v 55 := u4x3 h.g1.c269 (neg2 b8) (neg2 b12) (neg2 b53)
  exact u5x5 (d1990 v h) b52 (neg2 b88) b55 b63 b78

theorem d3199 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 91 ∨ v 66 ∨ v 6 ∨ ¬ v 89 ∨ v 33 ∨ ¬ v 7 ∨ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b49 : v 49 := u6x1 (d2608 v h) b48 b63 (neg2 b7) (neg2 b5) b66
  have b32 : ¬ v 32 := u6x0 (d3141 v h) b61 b6 (neg2 b7) (neg2 b5) b33
  have b46 : ¬ v 46 := u7x0 (d3176 v h) (neg2 b65) (neg2 b49) (neg2 b5) (neg2 b7) (neg2 b91) (neg2 b8)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b68 : v 68 := u4x3 h.g6.c1216 b46 b66 b48
  have b75 : v 75 := u5x2 (d2163 v h) b46 (neg2 b91) b48 b66
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  have b31 : v 31 := u3x2 h.g7.c1416 (neg2 b89) (neg2 b71)
  exact u5x5 (d2638 v h) (neg2 b31) (neg2 b24) b59 (neg2 b5) b61

theorem d3200 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 6 ∨ ¬ v 89 ∨ v 63 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b33 : ¬ v 33 := u4x0 (d3198 v h) b63 b48 (neg2 b60)
  have b92 : ¬ v 92 := u4x0 (d3174 v h) b63 b48 (neg2 b60)
  have b7 : v 7 := u3x0 (d3189 v h) b92 (neg2 b60)
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b5 : ¬ v 5 := u10x0 (d3199 v h) (neg2 b91) b66 b6 (neg2 b89) b33 (neg2 b7) b63 (neg2 b8) b48
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8)
  have b12 : v 12 := u4x2 h.g4.c705 b6 b63 b14
  have b64 : v 64 := u3x1 (d1857 v h) b14 b6
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  have b18 : v 18 := u4x0 h.g4.c809 b66 (neg2 b64) (neg2 b65)
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b39 : ¬ v 39 := u6x0 (d3097 v h) b59 (neg2 b18) (neg2 b65) (neg2 b7) b61
  have b32 : ¬ v 32 := u3x1 (d1779 v h) (neg2 b7) (neg2 b30)
  have b35 : ¬ v 35 := u3x2 (d1782 v h) (neg2 b13) (neg2 b30)
  have b19 : v 19 := u6x0 (d2106 v h) b15 b59 (neg2 b91) (neg2 b18) (neg2 b65)
  have b73 : ¬ v 73 := u3x1 h.g8.c1434 (neg2 b91) b39
  have b34 : v 34 := u4x2 h.g5.c1020 b32 b33 b35
  have b29 : ¬ v 29 := u3x2 (d1817 v h) (neg2 b34) (neg2 b12)
  have b74 : ¬ v 74 := u9x0 (d2305 v h) b39 (neg2 b19) (neg2 b18) b29 b66 (neg2 b30) (neg2 b7) b59
  have b47 : v 47 := u11x8 (d2876 v h) b61 b29 (neg2 b30) (neg2 b18) b73 b59 (neg2 b91) b66 (neg2 b7) b48
  have b72 : v 72 := u3x0 h.g8.c1446 b73 b74
  have b46 : ¬ v 46 := u4x2 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b47)
  have b75 : ¬ v 75 := u2x1 (d2504 v h) (neg2 b72)
  exact u5x5 (d2163 v h) b46 (neg2 b91) b75 b48 b66

theorem d3201 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 66 ∨ v 6 ∨ ¬ v 89 ∨ v 33 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b32 : ¬ v 32 := u6x0 (d3141 v h) b61 b6 (neg2 b7) (neg2 b5) b33
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b70 : ¬ v 70 := u4x2 h.g5.c1015 b32 b33 b68
  have b67 : v 67 := u4x2 h.g5.c1012 b32 b33 b68
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b28 : v 28 := u4x3 h.g5.c900 b24 (neg2 b66) (neg2 b67)
  have b31 : v 31 := u3x2 h.g7.c1416 (neg2 b89) (neg2 b71)
  have b14 : ¬ v 14 := u3x1 (d1812 v h) (neg2 b28) (neg2 b22)
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  exact u4x4 h.g5.c959 b30 b33 b59 (neg2 b71)

theorem d3202 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 89 ∨ v 63 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : ¬ v 33 := u4x0 (d3198 v h) b63 b48 (neg2 b60)
  have b92 : ¬ v 92 := u4x0 (d3174 v h) b63 b48 (neg2 b60)
  have b7 : v 7 := u3x0 (d3189 v h) b92 (neg2 b60)
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b66 : v 66 := u6x0 (d3200 v h) b6 (neg2 b89) b63 b48 (neg2 b60)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b5 : ¬ v 5 := u6x0 (d3201 v h) (neg2 b66) b6 (neg2 b89) b33 (neg2 b7)
  have b62 : ¬ v 62 := u3x1 (d1841 v h) b5 (neg2 b60)
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b70 : ¬ v 70 := u4x2 h.g5.c934 b29 b33 b62
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8)
  have b28 : ¬ v 28 := u3x0 (d1776 v h) (neg2 b13) (neg2 b23)
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b12 : v 12 := u4x2 h.g4.c705 b6 b63 b14
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  have b31 : v 31 := u3x2 h.g7.c1416 (neg2 b89) (neg2 b71)
  have b27 : ¬ v 27 := u3x0 (d1811 v h) (neg2 b22) (neg2 b12)
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b24 : ¬ v 24 := u4x1 h.g1.c385 (neg2 b23) (neg2 b30) (neg2 b31)
  exact u4x4 h.g4.c894 b24 b63 b27 b28

theorem d3204 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 91 ∨ v 66 ∨ ¬ v 13 ∨ ¬ v 7 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b46 : ¬ v 46 := u4x2 h.g0.c123 (neg2 b7) (neg2 b13) (neg2 b49)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  exact u5x5 (d2163 v h) b46 (neg2 b91) b75 b48 b66

theorem d3205 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 13 ∨ ¬ v 6 ∨ ¬ v 7 ∨ v 92 ∨ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b49 : ¬ v 49 := u6x0 (d3204 v h) (neg2 b91) b66 (neg2 b13) (neg2 b7) b48
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  exact u4x4 h.g1.c243 (neg2 b6) (neg2 b8) (neg2 b45) (neg2 b46)

theorem d3206 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 63 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b33 : ¬ v 33 := u4x0 (d3198 v h) b63 b48 (neg2 b60)
  have b92 : ¬ v 92 := u4x0 (d3174 v h) b63 b48 (neg2 b60)
  have b7 : v 7 := u3x0 (d3189 v h) b92 (neg2 b60)
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b6 : v 6 := u5x0 (d3202 v h) (neg2 b89) b63 b48 (neg2 b60)
  have b5 : ¬ v 5 := u4x0 h.g0.c12 (neg2 b7) (neg2 b6) (neg2 b8)
  have b62 : ¬ v 62 := u3x1 (d1841 v h) b5 (neg2 b60)
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b32 : ¬ v 32 := u6x0 (d3159 v h) (neg2 b6) b62 (neg2 b89) b33 (neg2 b8)
  have b66 : v 66 := u8x0 (d3205 v h) (neg2 b13) (neg2 b6) (neg2 b7) b92 b63 (neg2 b8) b48
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x1 (d1808 v h) (neg2 b22) (neg2 b6)
  have b28 : ¬ v 28 := u3x0 (d1776 v h) (neg2 b13) (neg2 b23)
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b67 : ¬ v 67 := u4x2 h.g5.c900 b24 (neg2 b66) b28
  exact u4x4 h.g5.c1012 b32 b33 b67 b68

theorem d3207 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 5 ∨ ¬ v 88 ∨ v 33 ∨ ¬ v 7 ∨ v 92 ∨ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b49 : v 49 := u6x1 (d2608 v h) b48 b63 (neg2 b7) (neg2 b5) b66
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b75 : v 75 := u7x0 (d2916 v h) (neg2 b88) (neg2 b91) b63 (neg2 b7) (neg2 b5) b48
  have b73 : ¬ v 73 := u5x0 (d2227 v h) (neg2 b88) (neg2 b5) (neg2 b7) (neg2 b91)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b30 : ¬ v 30 := u10x0 (d2914 v h) (neg2 b75) b48 (neg2 b18) (neg2 b43) b73 b59 (neg2 b64) b66 (neg2 b7)
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b70 : v 70 := u4x2 (d2290 v h) b30 b33 b59
  have b12 : v 12 := u4x2 h.g4.c705 b6 b63 b14
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  exact u7x7 (d3092 v h) (neg2 b32) (neg2 b88) (neg2 b12) (neg2 b7) (neg2 b5) b63 (neg2 b8)

theorem d3208 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 67 ∨ v 69 ∨ v 6 ∨ ¬ v 5 ∨ ¬ v 88 ∨ v 33 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b32 : ¬ v 32 := u6x0 (d3141 v h) b61 b6 (neg2 b7) (neg2 b5) b33
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b71 : ¬ v 71 := u4x3 h.g5.c1013 b32 b33 b67
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  exact u3x3 h.g7.c1408 (neg2 b88) (neg2 b70) b31

theorem d3209 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b92 : ¬ v 92 := u4x0 (d3174 v h) b63 b48 (neg2 b60)
  have b7 : v 7 := u3x0 (d3189 v h) b92 (neg2 b60)
  have b33 : ¬ v 33 := u4x0 (d3198 v h) b63 b48 (neg2 b60)
  have b89 : ¬ v 89 := u4x0 (d3206 v h) b63 b48 (neg2 b60)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b5 : v 5 := u3x2 h.g7.c1405 (neg2 b88) (neg2 b60)
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b66 : v 66 := u9x0 (d3207 v h) (neg2 b5) (neg2 b88) b33 (neg2 b7) b92 b63 (neg2 b8) b48
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b67 : ¬ v 67 := u3x1 h.g7.c1407 (neg2 b88) b24
  have b61 : v 61 := u8x0 (d3208 v h) b67 b69 b6 (neg2 b5) (neg2 b88) b33 (neg2 b7)
  have b12 : v 12 := u3x1 (d1862 v h) (neg2 b61) b6
  have b32 : ¬ v 32 := u7x0 (d3092 v h) (neg2 b88) (neg2 b12) (neg2 b7) (neg2 b5) b63 (neg2 b8)
  have b27 : ¬ v 27 := u3x0 (d1811 v h) (neg2 b22) (neg2 b12)
  have b68 : v 68 := u4x3 h.g5.c1012 b32 b33 b67
  exact u4x4 h.g5.c902 b24 (neg2 b66) b27 (neg2 b68)

theorem d3210 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 31 ∨ ¬ v 33 ∨ ¬ v 67 ∨ v 61 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  exact u4x4 h.g4.c880 b23 b26 (neg2 b67) b61

theorem d3211 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 47 ∨ ¬ v 46 ∨ v 61 ∨ ¬ v 89 ∨ ¬ v 5 ∨ ¬ v 7 ∨ v 72 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b40 : v 40 := u7x1 (d2397 v h) (neg2 b39) (neg2 b89) (neg2 b5) b72 (neg2 b7) b61
  exact u4x4 h.g3.c541 (neg2 b39) (neg2 b40) (neg2 b46) (neg2 b47)

theorem d3212 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 41 ∨ ¬ v 38 ∨ ¬ v 91 ∨ ¬ v 89 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b31 : v 31 := u3x2 h.g7.c1416 (neg2 b89) (neg2 b71)
  have b34 : v 34 := u4x2 h.g5.c1001 b32 b66 (neg2 b71)
  exact u4x4 h.g2.c476 (neg2 b31) (neg2 b34) (neg2 b38) (neg2 b41)

theorem d3213 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 7 ∨ ¬ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b92 : ¬ v 92 := u3x0 h.g8.c1440 (neg2 b65) b18
  have b64 : ¬ v 64 := u4x2 h.g4.c809 b18 b66 (neg2 b65)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b14 : v 14 := u3x0 (d1857 v h) b64 b6
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b49 : ¬ v 49 := u4x3 h.g1.c249 (neg2 b8) (neg2 b14) (neg2 b46)
  have b44 : ¬ v 44 := u3x0 (d1791 v h) (neg2 b7) (neg2 b46)
  have b47 : v 47 := u4x1 h.g6.c1182 b44 b48 b49
  have b39 : ¬ v 39 := u8x0 (d3211 v h) (neg2 b47) (neg2 b46) b61 (neg2 b89) (neg2 b5) (neg2 b7) b72
  have b73 : ¬ v 73 := u3x1 h.g8.c1434 (neg2 b91) b39
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b38 : v 38 := u3x2 h.g7.c1417 (neg2 b89) (neg2 b74)
  have b41 : v 41 := u4x2 h.g6.c1109 b39 b66 (neg2 b74)
  have b32 : v 32 := u6x0 (d3212 v h) (neg2 b41) (neg2 b38) (neg2 b91) (neg2 b89) (neg2 b63)
  have b33 : ¬ v 33 := u4x1 h.g2.c499 (neg2 b32) (neg2 b46) (neg2 b47)
  exact u6x6 (d3141 v h) (neg2 b32) b61 b6 (neg2 b7) (neg2 b5) b33

theorem d3217 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 7 ∨ ¬ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b89 : ¬ v 89 := u7x0 (d3213 v h) (neg2 b5) b6 (neg2 b7) (neg2 b63) (neg2 b8) b48
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b91 : ¬ v 91 := u3x0 h.g8.c1432 (neg2 b64) b18
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b14 : ¬ v 14 := u4x1 (d2285 v h) (neg2 b63) (neg2 b8) (neg2 b64)
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b65 : ¬ v 65 := u4x3 h.g4.c818 b18 (neg2 b63) (neg2 b64)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b45 : v 45 := u4x0 h.g6.c1207 b47 b48 b65
  have b44 : ¬ v 44 := u3x0 (d1790 v h) (neg2 b5) (neg2 b45)
  have b53 : ¬ v 53 := u10x1 (d2425 v h) (neg2 b8) b6 (neg2 b12) (neg2 b45) b66 (neg2 b5) b65 (neg2 b7) (neg2 b92)
  have b49 : v 49 := u4x3 h.g6.c1176 b44 b47 b59
  exact u7x7 (d2433 v h) b53 b18 (neg2 b63) (neg2 b88) (neg2 b49) (neg2 b45) (neg2 b92)

theorem d3218 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 33 ∨ ¬ v 47 ∨ ¬ v 88 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 7 ∨ ¬ v 63 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b91 : ¬ v 91 := u3x0 h.g8.c1432 (neg2 b64) b18
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b14 : ¬ v 14 := u4x1 (d2285 v h) (neg2 b63) (neg2 b8) (neg2 b64)
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b65 : ¬ v 65 := u4x3 h.g4.c818 b18 (neg2 b63) (neg2 b64)
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b32 : v 32 := u4x0 (d2932 v h) b35 (neg2 b92) (neg2 b63)
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b45 : v 45 := u3x2 h.g7.c1410 (neg2 b88) (neg2 b76)
  have b53 : ¬ v 53 := u10x1 (d2425 v h) (neg2 b8) b6 (neg2 b12) (neg2 b45) b66 (neg2 b5) b65 (neg2 b7) (neg2 b92)
  exact u7x7 (d2417 v h) b53 b78 b66 (neg2 b88) (neg2 b49) (neg2 b45) (neg2 b92)

theorem d3220 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 32 ∨ ¬ v 92 ∨ ¬ v 12 ∨ ¬ v 88 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b35 : v 35 := u4x1 (d2932 v h) b32 (neg2 b92) (neg2 b63)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b42 : v 42 := u5x1 (d2428 v h) b39 (neg2 b12) b66 (neg2 b92)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b38 : ¬ v 38 := u4x2 h.g2.c477 (neg2 b31) (neg2 b35) (neg2 b42)
  exact u3x3 h.g7.c1409 (neg2 b88) (neg2 b73) b38

theorem d3221 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 7 ∨ ¬ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : v 47 := u7x0 (d3217 v h) (neg2 b5) b6 (neg2 b7) (neg2 b63) (neg2 b8) b48
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b89 : ¬ v 89 := u7x0 (d3213 v h) (neg2 b5) b6 (neg2 b7) (neg2 b63) (neg2 b8) b48
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b91 : ¬ v 91 := u3x0 h.g8.c1432 (neg2 b64) b18
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b14 : ¬ v 14 := u4x1 (d2285 v h) (neg2 b63) (neg2 b8) (neg2 b64)
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b65 : ¬ v 65 := u4x3 h.g4.c818 b18 (neg2 b63) (neg2 b64)
  have b49 : ¬ v 49 := u9x0 (d3218 v h) (neg2 b33) (neg2 b47) (neg2 b88) (neg2 b5) b6 (neg2 b7) (neg2 b63) (neg2 b8)
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b32 : ¬ v 32 := u4x0 h.g2.c499 (neg2 b33) (neg2 b46) (neg2 b47)
  have b39 : v 39 := u6x0 (d3220 v h) b32 (neg2 b92) (neg2 b12) (neg2 b88) (neg2 b63)
  have b38 : ¬ v 38 := u4x2 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b39)
  have b41 : ¬ v 41 := u4x3 h.g1.c227 (neg2 b8) (neg2 b12) (neg2 b39)
  have b40 : ¬ v 40 := u4x1 h.g3.c541 (neg2 b39) (neg2 b46) (neg2 b47)
  exact u4x4 h.g6.c1099 b38 b40 b41 b65

theorem d3222 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 33 ∨ ¬ v 92 ∨ ¬ v 21 ∨ v 59 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 7 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b32 : ¬ v 32 := u6x0 (d3141 v h) b61 b6 (neg2 b7) (neg2 b5) b33
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b35 : v 35 := u4x1 (d2932 v h) b32 (neg2 b92) (neg2 b63)
  exact u4x4 h.g1.c305 (neg2 b16) (neg2 b21) (neg2 b30) (neg2 b35)

theorem d3223 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 49 ∨ v 33 ∨ ¬ v 47 ∨ ¬ v 12 ∨ ¬ v 88 ∨ ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 63 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b91 : ¬ v 91 := u3x0 h.g8.c1432 (neg2 b64) b18
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b65 : ¬ v 65 := u4x3 h.g4.c818 b18 (neg2 b63) (neg2 b64)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b35 : v 35 := u4x1 (d2932 v h) b32 (neg2 b92) (neg2 b63)
  have b39 : v 39 := u6x0 (d3220 v h) b32 (neg2 b92) (neg2 b12) (neg2 b88) (neg2 b63)
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b38 : ¬ v 38 := u4x2 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b39)
  have b41 : ¬ v 41 := u4x3 h.g1.c227 (neg2 b8) (neg2 b12) (neg2 b39)
  have b31 : v 31 := u4x0 h.g5.c988 b33 (neg2 b70) b65
  have b40 : v 40 := u4x1 h.g6.c1099 b38 b41 b65
  have b45 : ¬ v 45 := u4x2 h.g2.c498 (neg2 b31) (neg2 b35) (neg2 b49)
  have b46 : ¬ v 46 := u4x2 h.g3.c541 (neg2 b39) (neg2 b40) (neg2 b47)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d3224 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 33 ∨ v 59 ∨ ¬ v 88 ∨ ¬ v 5 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b30 : ¬ v 30 := u3x2 (d1779 v h) (neg2 b7) (neg2 b32)
  have b31 : ¬ v 31 := u4x2 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b32)
  have b70 : v 70 := u4x2 (d2290 v h) b30 b33 b59
  exact u3x3 h.g7.c1408 (neg2 b88) (neg2 b70) b31

theorem d3225 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 6 ∨ ¬ v 7 ∨ ¬ v 63 ∨ ¬ v 8 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b89 : ¬ v 89 := u7x0 (d3213 v h) (neg2 b5) b6 (neg2 b7) (neg2 b63) (neg2 b8) b48
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b14 : ¬ v 14 := u4x1 (d2285 v h) (neg2 b63) (neg2 b8) (neg2 b64)
  have b65 : ¬ v 65 := u4x3 h.g4.c818 b18 (neg2 b63) (neg2 b64)
  have b91 : ¬ v 91 := u3x0 h.g8.c1432 (neg2 b64) b18
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b47 : v 47 := u7x0 (d3217 v h) (neg2 b5) b6 (neg2 b7) (neg2 b63) (neg2 b8) b48
  have b33 : ¬ v 33 := u7x0 (d3221 v h) (neg2 b5) b6 (neg2 b7) (neg2 b63) (neg2 b8) b48
  have b32 : ¬ v 32 := u6x0 (d3224 v h) b33 b59 (neg2 b88) (neg2 b5) (neg2 b7)
  have b39 : v 39 := u6x0 (d3220 v h) b32 (neg2 b92) (neg2 b12) (neg2 b88) (neg2 b63)
  have b49 : ¬ v 49 := u10x1 (d3223 v h) b32 b33 (neg2 b47) (neg2 b12) (neg2 b88) (neg2 b5) (neg2 b7) (neg2 b63) (neg2 b8)
  have b38 : ¬ v 38 := u4x2 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b39)
  have b41 : ¬ v 41 := u4x3 h.g1.c227 (neg2 b8) (neg2 b12) (neg2 b39)
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b40 : v 40 := u4x1 h.g6.c1099 b38 b41 b65
  exact u4x4 h.g3.c541 (neg2 b39) (neg2 b40) (neg2 b46) (neg2 b47)

theorem d3226 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 7 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b63 : v 63 := u3x0 (d3209 v h) b48 (neg2 b60)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b5 : ¬ v 5 := u6x0 (d3225 v h) b6 (neg2 b7) (neg2 b63) (neg2 b8) b48
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8)
  have b64 : ¬ v 64 := u4x2 h.g4.c809 b18 b66 (neg2 b65)
  exact u3x3 (d1857 v h) b14 b64 b6

theorem d3227 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 55 ∨ ¬ v 52 ∨ ¬ v 91 ∨ ¬ v 89 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b31 : v 31 := u3x2 h.g7.c1416 (neg2 b89) (neg2 b71)
  have b34 : v 34 := u4x2 h.g5.c1001 b32 b66 (neg2 b71)
  exact u4x4 h.g2.c518 (neg2 b31) (neg2 b34) (neg2 b52) (neg2 b55)

theorem d3228 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b63 : v 63 := u3x0 (d3209 v h) b48 (neg2 b60)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b6 : v 6 := u4x0 (d3226 v h) (neg2 b7) b48 (neg2 b60)
  have b5 : ¬ v 5 := u4x0 h.g0.c12 (neg2 b7) (neg2 b6) (neg2 b8)
  have b87 : ¬ v 87 := u2x0 (d1885 v h) b5
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b62 : ¬ v 62 := u3x1 (d1841 v h) b5 (neg2 b60)
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b92 : ¬ v 92 := u3x0 h.g8.c1440 (neg2 b65) b18
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b43 : ¬ v 43 := u3x0 (d1827 v h) (neg2 b46) (neg2 b8)
  have b45 : ¬ v 45 := u4x2 h.g1.c243 (neg2 b6) (neg2 b8) (neg2 b46)
  have b47 : v 47 := u4x1 h.g6.c1153 b43 b48 b62
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b53 : ¬ v 53 := u9x2 (d2470 v h) (neg2 b7) b62 (neg2 b8) b77 b48 (neg2 b65) b66 (neg2 b91)
  have b79 : ¬ v 79 := u3x1 h.g8.c1436 (neg2 b91) b53
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b52 : v 52 := u3x2 h.g7.c1419 (neg2 b89) (neg2 b80)
  have b55 : v 55 := u4x2 h.g7.c1325 b53 b66 (neg2 b80)
  have b32 : v 32 := u6x0 (d3227 v h) (neg2 b55) (neg2 b52) (neg2 b91) (neg2 b89) (neg2 b63)
  have b33 : ¬ v 33 := u4x1 h.g2.c499 (neg2 b32) (neg2 b46) (neg2 b47)
  exact u6x6 (d3159 v h) (neg2 b32) (neg2 b6) b62 (neg2 b89) b33 (neg2 b8)

theorem d3229 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 6 ∨ v 65 ∨ v 62 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b45 : v 45 := u4x0 h.g6.c1207 b47 b48 b65
  have b43 : v 43 := u4x0 h.g6.c1153 b47 b48 b62
  exact u3x3 (d1826 v h) (neg2 b45) (neg2 b43) (neg2 b6)

theorem d3230 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 33 ∨ ¬ v 47 ∨ ¬ v 40 ∨ ¬ v 92 ∨ v 72 ∨ v 66 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : ¬ v 49 := u4x3 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b47)
  have b42 : ¬ v 42 := u4x3 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b40)
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b39 : v 39 := u5x0 (d2396 v h) b42 b66 b72 (neg2 b92)
  exact u4x4 h.g3.c541 (neg2 b39) (neg2 b40) (neg2 b46) (neg2 b47)

theorem d3231 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 47 ∨ ¬ v 40 ∨ ¬ v 92 ∨ ¬ v 63 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b35 : ¬ v 35 := u8x0 (d3230 v h) (neg2 b33) (neg2 b47) (neg2 b40) (neg2 b92) b72 b66 b48
  have b32 : v 32 := u4x0 (d2932 v h) b35 (neg2 b92) (neg2 b63)
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  have b39 : ¬ v 39 := u4x2 h.g2.c478 (neg2 b32) (neg2 b33) (neg2 b40)
  have b49 : v 49 := u4x3 h.g6.c1218 b46 b66 b48
  have b42 : v 42 := u5x1 (d2396 v h) b39 b66 b72 (neg2 b92)
  exact u4x4 h.g3.c545 (neg2 b40) (neg2 b42) (neg2 b47) (neg2 b49)

theorem d3232 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b8 : v 8 := u3x0 (d3079 v h) b48 (neg2 b60)
  have b63 : v 63 := u3x0 (d3209 v h) b48 (neg2 b60)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b7 : ¬ v 7 := u3x0 (d3228 v h) b48 (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b21 : ¬ v 21 := u3x1 (d1770 v h) (neg2 b13) (neg2 b16)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b64 : ¬ v 64 := u4x2 h.g4.c810 b18 b66 b21
  have b5 : v 5 := u3x0 (d1840 v h) (neg2 b60) b65
  have b6 : v 6 := u3x2 (d1855 v h) b65 b64
  have b38 : ¬ v 38 := u8x0 (d2276 v h) b72 (neg2 b8) (neg2 b92) (neg2 b13) (neg2 b5) (neg2 b6) b66
  have b40 : v 40 := u4x1 h.g6.c1093 b38 b64 b65
  have b47 : v 47 := u5x0 (d3229 v h) (neg2 b6) b65 b62 b48
  have b33 : ¬ v 33 := u6x0 (d3231 v h) (neg2 b47) (neg2 b40) (neg2 b92) (neg2 b63) b48
  have b31 : v 31 := u4x0 h.g5.c985 b33 b64 b65
  have b35 : ¬ v 35 := u4x3 h.g0.c78 (neg2 b5) (neg2 b13) (neg2 b31)
  have b32 : ¬ v 32 := u4x3 h.g0.c201 (neg2 b6) (neg2 b8) (neg2 b31)
  exact u4x4 (d2932 v h) b32 b35 (neg2 b92) (neg2 b63)

theorem d3233 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 31 ∨ ¬ v 49 ∨ ¬ v 89 ∨ v 47 ∨ ¬ v 92 ∨ v 8 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b45 : ¬ v 45 := u6x0 (d2378 v h) b47 b61 (neg2 b92) (neg2 b7) (neg2 b5)
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b75 : ¬ v 75 := u2x1 (d2864 v h) (neg2 b69)
  have b44 : ¬ v 44 := u12x1 (d2870 v h) (neg2 b69) (neg2 b92) (neg2 b89) b66 (neg2 b49) b31 b63 b47 (neg2 b7) (neg2 b5) b8
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  exact u4x4 h.g6.c1177 b44 b47 (neg2 b76) b61

theorem d3234 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 42 ∨ ¬ v 44 ∨ ¬ v 92 ∨ v 66 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b72 : v 72 := u5x3 (d2396 v h) b39 b42 b66 (neg2 b92)
  have b41 : v 41 := u4x2 h.g6.c1110 b39 b66 b42
  have b37 : v 37 := u2x1 (d1882 v h) (neg2 b72)
  exact u4x4 h.g3.c535 (neg2 b37) (neg2 b41) (neg2 b44) (neg2 b48)

theorem d3235 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 19 ∨ ¬ v 18 ∨ ¬ v 89 ∨ v 61 ∨ ¬ v 5 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b37 : ¬ v 37 := u3x0 (d1785 v h) (neg2 b39) (neg2 b7)
  have b40 : ¬ v 40 := u4x3 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39)
  have b72 : ¬ v 72 := u2x0 (d1882 v h) b37
  exact u7x7 (d2397 v h) (neg2 b39) b40 (neg2 b89) (neg2 b5) b72 (neg2 b7) b61

theorem d3236 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 35 ∨ v 39 ∨ ¬ v 49 ∨ v 77 ∨ v 47 ∨ v 61 ∨ ¬ v 92 ∨ ¬ v 33 ∨ v 66 ∨ v 87 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b42 : ¬ v 42 := u9x1 (d2619 v h) (neg2 b33) (neg2 b48) (neg2 b35) (neg2 b49) (neg2 b92) b61 (neg2 b14) b87
  have b43 : ¬ v 43 := u3x0 (d1830 v h) (neg2 b49) (neg2 b14)
  have b44 : ¬ v 44 := u6x2 (d3234 v h) b39 b42 (neg2 b92) b66 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b76 : ¬ v 76 := u4x2 h.g6.c1177 b44 b47 b61
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d3237 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 39 ∨ ¬ v 49 ∨ v 77 ∨ v 47 ∨ ¬ v 92 ∨ v 8 ∨ ¬ v 33 ∨ v 66 ∨ v 87 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b14 : ¬ v 14 := u12x0 (d3236 v h) (neg2 b35) b39 (neg2 b49) b77 b47 b61 (neg2 b92) (neg2 b33) b66 b87 (neg2 b48)
  have b59 : ¬ v 59 := u3x0 (d1869 v h) b14 b8
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b44 : v 44 := u4x0 h.g6.c1174 b47 b59 b61
  have b42 : v 42 := u5x1 (d2428 v h) b39 (neg2 b12) b66 (neg2 b92)
  have b41 : ¬ v 41 := u4x0 h.g3.c546 (neg2 b42) (neg2 b48) (neg2 b49)
  have b40 : ¬ v 40 := u4x2 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b42)
  have b37 : ¬ v 37 := u4x0 h.g3.c536 (neg2 b42) (neg2 b44) (neg2 b49)
  exact u4x4 h.g5.c1072 b37 b40 b41 b61

theorem d3238 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 49 ∨ v 32 ∨ ¬ v 89 ∨ v 47 ∨ ¬ v 92 ∨ v 8 ∨ ¬ v 33 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b69 : v 69 := u5x2 (d3041 v h) b32 b35 b66 (neg2 b92)
  have b67 : v 67 := u4x2 h.g5.c996 b32 b66 b35
  have b31 : v 31 := u11x1 (d3233 v h) (neg2 b69) (neg2 b49) (neg2 b89) b47 (neg2 b92) b8 b66 (neg2 b5) b63 (neg2 b7)
  exact u6x6 (d3210 v h) (neg2 b24) (neg2 b31) (neg2 b33) (neg2 b67) b61 (neg2 b5)

theorem d3239 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 32 ∨ ¬ v 89 ∨ v 47 ∨ ¬ v 92 ∨ v 8 ∨ ¬ v 33 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b45 : ¬ v 45 := u6x0 (d2378 v h) b47 b61 (neg2 b92) (neg2 b7) (neg2 b5)
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b35 : v 35 := u12x0 (d3238 v h) (neg2 b49) b32 (neg2 b89) b47 (neg2 b92) b8 (neg2 b33) b66 (neg2 b5) b63 (neg2 b7)
  have b39 : v 39 := u11x1 (d3237 v h) (neg2 b35) (neg2 b49) b77 b47 (neg2 b92) b8 (neg2 b33) b66 b87 (neg2 b48)
  have b38 : ¬ v 38 := u4x2 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b39)
  have b59 : v 59 := u6x1 (d3097 v h) (neg2 b39) (neg2 b18) (neg2 b65) (neg2 b7) b61
  have b19 : ¬ v 19 := u7x1 (d3235 v h) (neg2 b39) (neg2 b18) (neg2 b89) b61 (neg2 b5) (neg2 b7)
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b64 : ¬ v 64 := u4x2 h.g4.c800 b16 b19 (neg2 b65)
  have b42 : ¬ v 42 := u9x1 (d2619 v h) (neg2 b33) (neg2 b48) (neg2 b35) (neg2 b49) (neg2 b92) b61 (neg2 b14) b87
  exact u4x4 h.g5.c1077 b38 b63 b64 b42

theorem d3240 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 89 ∨ v 47 ∨ ¬ v 92 ∨ v 8 ∨ ¬ v 33 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b80 : ¬ v 80 := u5x0 (d2157 v h) (neg2 b7) (neg2 b92) (neg2 b5) (neg2 b89)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b45 : ¬ v 45 := u6x0 (d2378 v h) b47 b61 (neg2 b92) (neg2 b7) (neg2 b5)
  have b49 : ¬ v 49 := u12x0 (d3239 v h) b32 (neg2 b89) b47 (neg2 b92) b8 (neg2 b33) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b64 : v 64 := u4x2 h.g6.c1185 b45 b63 b49
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b19 : v 19 := u4x1 h.g4.c800 b16 (neg2 b64) (neg2 b65)
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b35 : v 35 := u5x1 (d3041 v h) b32 b69 b66 (neg2 b92)
  have b39 : ¬ v 39 := u7x0 (d3235 v h) (neg2 b19) (neg2 b18) (neg2 b89) b61 (neg2 b5) (neg2 b7)
  have b54 : ¬ v 54 := u8x0 (d2852 v h) (neg2 b19) b78 (neg2 b35) b66 (neg2 b18) (neg2 b92) (neg2 b33)
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b42 : v 42 := u6x1 (d3234 v h) b39 (neg2 b44) (neg2 b92) b66 (neg2 b48)
  have b51 : v 51 := u4x0 h.g7.c1285 b54 (neg2 b79) b61
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b40 : ¬ v 40 := u4x2 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b42)
  have b52 : ¬ v 52 := u3x1 (d1796 v h) (neg2 b5) (neg2 b51)
  have b37 : v 37 := u4x0 h.g5.c1069 b40 (neg2 b73) b61
  have b56 : v 56 := u5x1 (d2004 v h) b52 (neg2 b89) b63 b78
  exact u4x4 h.g3.c557 (neg2 b37) (neg2 b42) (neg2 b51) (neg2 b56)

theorem d3241 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 47 ∨ ¬ v 92 ∨ v 8 ∨ ¬ v 33 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b45 : ¬ v 45 := u6x0 (d2378 v h) b47 b61 (neg2 b92) (neg2 b7) (neg2 b5)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b32 : v 32 := u11x0 (d3240 v h) (neg2 b89) b47 (neg2 b92) b8 (neg2 b33) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b34 : ¬ v 34 := u6x4 (d2376 v h) (neg2 b65) (neg2 b7) (neg2 b92) (neg2 b33) (neg2 b32)
  have b31 : ¬ v 31 := u4x2 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b32)
  have b59 : v 59 := u6x3 (d2861 v h) (neg2 b18) (neg2 b32) (neg2 b65) (neg2 b33) (neg2 b7)
  have b19 : ¬ v 19 := u4x1 h.g1.c310 (neg2 b18) (neg2 b32) (neg2 b33)
  have b35 : v 35 := u4x3 h.g5.c975 b31 b63 b34
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b64 : ¬ v 64 := u4x2 h.g4.c800 b16 b19 (neg2 b65)
  have b49 : v 49 := u4x3 h.g6.c1185 b45 b63 b64
  have b39 : v 39 := u11x1 (d3237 v h) (neg2 b35) (neg2 b49) b77 b47 (neg2 b92) b8 (neg2 b33) b66 b87 (neg2 b48)
  have b42 : ¬ v 42 := u9x1 (d2619 v h) (neg2 b33) (neg2 b48) (neg2 b35) (neg2 b49) (neg2 b92) b61 (neg2 b14) b87
  have b38 : ¬ v 38 := u4x2 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b39)
  exact u4x4 h.g5.c1077 b38 b63 b64 b42

theorem d3242 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 92 ∨ v 8 ∨ ¬ v 33 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b45 : ¬ v 45 := u6x0 (d2378 v h) b47 b61 (neg2 b92) (neg2 b7) (neg2 b5)
  have b89 : ¬ v 89 := u10x0 (d3241 v h) b47 (neg2 b92) b8 (neg2 b33) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b76 : ¬ v 76 := u6x2 (d2414 v h) b45 b89 (neg2 b7) b47 (neg2 b92)
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b44 : v 44 := u4x0 h.g6.c1174 b47 b59 b61
  have b46 : ¬ v 46 := u3x2 (d1791 v h) (neg2 b44) (neg2 b7)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b75 : v 75 := u3x0 h.g8.c1447 b76 b77
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b65 : v 65 := u3x1 (d1861 v h) b12 b6
  have b49 : ¬ v 49 := u3x1 (d1830 v h) (neg2 b43) (neg2 b14)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b67 : v 67 := u4x2 h.g6.c1212 b46 b66 b49
  have b70 : v 70 := u8x0 (d2643 v h) (neg2 b92) (neg2 b19) (neg2 b18) b59 b61 (neg2 b7) b69
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b31 : ¬ v 31 := u6x1 (d3210 v h) (neg2 b24) (neg2 b33) (neg2 b67) b61 (neg2 b5)
  exact u3x3 h.g7.c1408 (neg2 b88) (neg2 b70) b31

theorem d3243 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 34 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b32 : v 32 := u4x0 h.g5.c1002 b66 b34 b35
  have b31 : v 31 := u4x0 h.g5.c975 b63 b34 b35
  exact u4x4 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31) (neg2 b32)

theorem d3244 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 89 ∨ ¬ v 47 ∨ v 61 ∨ ¬ v 92 ∨ ¬ v 33 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b80 : ¬ v 80 := u5x0 (d2157 v h) (neg2 b7) (neg2 b92) (neg2 b5) (neg2 b89)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b35 : v 35 := u6x0 (d3243 v h) b34 b66 (neg2 b5) b63 (neg2 b7)
  have b49 : ¬ v 49 := u4x3 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b47)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b46 : ¬ v 46 := u4x2 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b47)
  have b39 : ¬ v 39 := u7x0 (d3235 v h) (neg2 b19) (neg2 b18) (neg2 b89) b61 (neg2 b5) (neg2 b7)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b76 : ¬ v 76 := u4x2 h.g6.c1215 b46 b66 b49
  have b67 : v 67 := u4x2 h.g6.c1212 b46 b66 b49
  have b75 : v 75 := u3x0 h.g8.c1447 b76 b77
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b73 : v 73 := u8x1 (d2896 v h) b72 (neg2 b26) (neg2 b89) b61 (neg2 b92) (neg2 b7) (neg2 b5)
  have b42 : v 42 := u6x1 (d3234 v h) b39 (neg2 b44) (neg2 b92) b66 (neg2 b48)
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b54 : ¬ v 54 := u8x0 (d2852 v h) (neg2 b19) b78 (neg2 b35) b66 (neg2 b18) (neg2 b92) (neg2 b33)
  have b40 : ¬ v 40 := u4x2 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b42)
  have b51 : v 51 := u4x0 h.g7.c1285 b54 (neg2 b79) b61
  have b37 : v 37 := u4x0 h.g5.c1069 b40 (neg2 b73) b61
  have b52 : ¬ v 52 := u3x1 (d1796 v h) (neg2 b5) (neg2 b51)
  have b56 : ¬ v 56 := u4x3 h.g3.c557 (neg2 b37) (neg2 b42) (neg2 b51)
  exact u5x5 (d2004 v h) b52 b56 (neg2 b89) b63 b78

theorem d3245 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 47 ∨ v 61 ∨ ¬ v 92 ∨ ¬ v 33 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b35 : v 35 := u6x0 (d3243 v h) b34 b66 (neg2 b5) b63 (neg2 b7)
  have b49 : ¬ v 49 := u4x3 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b47)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b19 : ¬ v 19 := u11x0 (d3244 v h) (neg2 b89) (neg2 b47) b61 (neg2 b92) (neg2 b33) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b64 : ¬ v 64 := u4x2 h.g4.c800 b16 b19 (neg2 b65)
  have b45 : v 45 := u4x0 h.g6.c1185 b63 b64 b49
  have b67 : v 67 := u7x1 (d2585 v h) b49 b66 b64 b63 (neg2 b7) (neg2 b5)
  have b26 : ¬ v 26 := u7x1 (d2635 v h) (neg2 b45) (neg2 b24) (neg2 b92) b61 (neg2 b7) (neg2 b5)
  exact u4x4 h.g4.c880 b23 b26 (neg2 b67) b61

theorem d3246 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 8 ∨ ¬ v 33 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b47 : v 47 := u10x0 (d3242 v h) (neg2 b92) b8 (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b35 : v 35 := u6x0 (d3243 v h) b34 b66 (neg2 b5) b63 (neg2 b7)
  have b49 : ¬ v 49 := u4x3 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b47)
  have b89 : ¬ v 89 := u10x0 (d3245 v h) (neg2 b47) b61 (neg2 b92) (neg2 b33) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b31 : ¬ v 31 := u8x4 (d2284 v h) b8 (neg2 b92) (neg2 b35) b66 (neg2 b5) (neg2 b7) (neg2 b88)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b65 : v 65 := u4x3 h.g5.c973 b31 b63 b34
  have b71 : ¬ v 71 := u4x3 h.g5.c974 b31 b63 b34
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b46 : ¬ v 46 := u6x0 (d2307 v h) (neg2 b5) (neg2 b7) (neg2 b65) (neg2 b92) b59
  have b75 : ¬ v 75 := u2x1 (d2864 v h) (neg2 b69)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b76 : ¬ v 76 := u4x2 h.g6.c1215 b46 b66 b49
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d3247 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 49 ∨ v 8 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  exact u3x3 (d1872 v h) b14 b12 b8

theorem d3248 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 73 ∨ ¬ v 44 ∨ ¬ v 49 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b41 : ¬ v 41 := u4x0 h.g3.c546 (neg2 b42) (neg2 b48) (neg2 b49)
  have b37 : ¬ v 37 := u4x0 h.g3.c536 (neg2 b42) (neg2 b44) (neg2 b49)
  have b74 : ¬ v 74 := u6x1 (d2660 v h) b41 b63 (neg2 b7) (neg2 b5) b66
  have b72 : ¬ v 72 := u2x0 (d1882 v h) b37
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d3249 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 70 ∨ v 32 ∨ ¬ v 44 ∨ ¬ v 49 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b35 : v 35 := u6x0 (d3243 v h) b34 b66 (neg2 b5) b63 (neg2 b7)
  have b71 : ¬ v 71 := u4x3 h.g5.c1001 b32 b66 b34
  have b30 : ¬ v 30 := u4x0 h.g2.c494 (neg2 b35) (neg2 b44) (neg2 b49)
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  exact u2x2 (d1881 v h) (neg2 b69) b30

theorem d3251 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 34 ∨ v 42 ∨ ¬ v 44 ∨ v 59 ∨ ¬ v 33 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b37 : ¬ v 37 := u4x0 h.g3.c535 (neg2 b41) (neg2 b44) (neg2 b48)
  have b40 : ¬ v 40 := u4x2 h.g2.c481 (neg2 b33) (neg2 b34) (neg2 b41)
  exact u4x4 h.g5.c1068 b37 b40 b59 b42

theorem d3252 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 42 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b39 : v 39 := u4x0 h.g6.c1110 b66 b41 b42
  have b38 : v 38 := u4x0 h.g5.c1083 b63 b41 b42
  exact u4x4 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b38) (neg2 b39)

theorem d3253 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 34 ∨ ¬ v 44 ∨ ¬ v 49 ∨ ¬ v 91 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  exact u9x9 (d3249 v h) b34 b70 b32 (neg2 b44) (neg2 b49) b66 (neg2 b5) b63 (neg2 b7)

theorem d3254 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 47 ∨ v 8 ∨ ¬ v 33 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b92 : ¬ v 92 := u9x0 (d3246 v h) b8 (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b44 : v 44 := u8x0 (d2296 v h) b47 (neg2 b91) b75 (neg2 b5) (neg2 b7) b6 b59
  have b45 : ¬ v 45 := u3x2 (d1790 v h) (neg2 b44) (neg2 b5)
  have b46 : ¬ v 46 := u3x2 (d1791 v h) (neg2 b44) (neg2 b7)
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b89 : ¬ v 89 := u3x0 h.g7.c1418 (neg2 b77) b45
  have b64 : v 64 := u4x2 h.g6.c1202 b45 b47 (neg2 b77)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b73 : ¬ v 73 := u5x0 (d2227 v h) (neg2 b88) (neg2 b5) (neg2 b7) (neg2 b91)
  have b42 : ¬ v 42 := u9x0 (d3248 v h) b73 (neg2 b44) (neg2 b49) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b41 : v 41 := u6x0 (d3252 v h) b42 b66 (neg2 b5) b63 (neg2 b7)
  have b34 : ¬ v 34 := u7x1 (d3251 v h) (neg2 b41) b42 (neg2 b44) b59 (neg2 b33) (neg2 b48)
  have b32 : v 32 := u9x0 (d3253 v h) b34 (neg2 b44) (neg2 b49) (neg2 b91) b66 (neg2 b5) b63 (neg2 b7)
  have b31 : ¬ v 31 := u4x2 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b32)
  have b65 : ¬ v 65 := u6x2 (d2861 v h) (neg2 b18) (neg2 b32) b59 (neg2 b33) (neg2 b7)
  exact u4x4 h.g5.c973 b31 b63 b34 b65

theorem d3255 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 19 ∨ v 70 ∨ v 45 ∨ v 49 ∨ v 59 ∨ ¬ v 91 ∨ ¬ v 33 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b64 : v 64 := u4x2 h.g6.c1185 b45 b63 b49
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b39 : ¬ v 39 := u7x0 (d3235 v h) (neg2 b19) (neg2 b18) (neg2 b89) b61 (neg2 b5) (neg2 b7)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b73 : ¬ v 73 := u3x1 h.g8.c1434 (neg2 b91) b39
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b31 : ¬ v 31 := u6x4 (d2887 v h) (neg2 b74) (neg2 b89) (neg2 b33) b59 (neg2 b5)
  exact u3x3 h.g7.c1416 (neg2 b89) (neg2 b71) b31

theorem d3256 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 34 ∨ v 52 ∨ ¬ v 88 ∨ ¬ v 44 ∨ v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b55 : v 55 := u5x2 (d1990 v h) b52 (neg2 b88) b63 b78
  have b54 : v 54 := u8x1 (d2230 v h) b52 (neg2 b88) (neg2 b44) b59 (neg2 b48) b78 b63
  exact u4x4 h.g3.c523 (neg2 b33) (neg2 b34) (neg2 b54) (neg2 b55)

theorem d3257 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 52 ∨ v 73 ∨ ¬ v 88 ∨ v 70 ∨ ¬ v 44 ∨ v 59 ∨ ¬ v 33 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b78 : v 78 := u9x0 (d3256 v h) (neg2 b34) b52 (neg2 b88) (neg2 b44) b59 (neg2 b33) b63 (neg2 b48)
  have b72 : ¬ v 72 := u2x1 (d1616 v h) (neg2 b78)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b41 : v 41 := u6x0 (d2660 v h) (neg2 b74) b63 (neg2 b7) (neg2 b5) b66
  exact u7x7 (d2609 v h) (neg2 b44) (neg2 b34) b70 (neg2 b41) (neg2 b74) (neg2 b48) b59

theorem d3258 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 30 ∨ ¬ v 35 ∨ v 61 ∨ v 59 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b40 : ¬ v 40 := u4x2 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b42)
  have b37 : v 37 := u4x0 h.g5.c1066 b40 b59 b61
  exact u4x4 h.g2.c473 (neg2 b30) (neg2 b35) (neg2 b37) (neg2 b42)

theorem d3259 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 88 ∨ v 32 ∨ v 47 ∨ v 8 ∨ ¬ v 33 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b92 : ¬ v 92 := u9x0 (d3246 v h) b8 (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b73 : ¬ v 73 := u5x0 (d2227 v h) (neg2 b88) (neg2 b5) (neg2 b7) (neg2 b91)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b49 : ¬ v 49 := u10x0 (d3254 v h) b47 b8 (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b46 : ¬ v 46 := u3x2 (d1791 v h) (neg2 b44) (neg2 b7)
  have b26 : v 26 := u4x1 h.g4.c877 b23 b59 b61
  have b52 : ¬ v 52 := u6x0 (d2292 v h) (neg2 b26) b61 (neg2 b24) (neg2 b5) b59
  have b34 : ¬ v 34 := u13x0 (d3257 v h) b52 b73 (neg2 b88) b70 (neg2 b44) b59 (neg2 b33) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b71 : ¬ v 71 := u4x3 h.g5.c1001 b32 b66 b34
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b12 : v 12 := u8x1 (d2223 v h) b8 b46 (neg2 b30) (neg2 b29) b47 (neg2 b91) b63
  have b54 : v 54 := u8x1 (d2230 v h) b52 (neg2 b88) (neg2 b44) b59 (neg2 b48) b78 b63
  exact u12x12 (d2298 v h) (neg2 b69) (neg2 b30) (neg2 b26) (neg2 b54) (neg2 b24) (neg2 b12) b63 (neg2 b5) (neg2 b7) b6 b59 (neg2 b88)

theorem d3260 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 88 ∨ v 70 ∨ ¬ v 44 ∨ v 47 ∨ v 59 ∨ ¬ v 91 ∨ ¬ v 33 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b73 : ¬ v 73 := u5x0 (d2227 v h) (neg2 b88) (neg2 b5) (neg2 b7) (neg2 b91)
  have b52 : v 52 := u13x1 (d3257 v h) (neg2 b34) b73 (neg2 b88) b70 (neg2 b44) b59 (neg2 b33) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b51 : ¬ v 51 := u3x2 (d1796 v h) (neg2 b5) (neg2 b52)
  have b53 : ¬ v 53 := u4x3 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b52)
  have b54 : v 54 := u8x1 (d2236 v h) (neg2 b52) (neg2 b91) (neg2 b88) b47 (neg2 b48) (neg2 b44) b59
  have b78 : ¬ v 78 := u2x0 (d1884 v h) b51
  have b79 : ¬ v 79 := u3x1 h.g8.c1436 (neg2 b91) b53
  have b55 : ¬ v 55 := u4x3 h.g3.c523 (neg2 b33) (neg2 b34) (neg2 b54)
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  exact u4x4 h.g7.c1325 b53 b66 b55 (neg2 b80)

theorem d3261 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 32 ∨ v 47 ∨ v 8 ∨ ¬ v 33 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b92 : ¬ v 92 := u9x0 (d3246 v h) b8 (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b49 : ¬ v 49 := u10x0 (d3254 v h) b47 b8 (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b61 : v 61 := u12x0 (d3259 v h) (neg2 b88) b32 b47 b8 (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b34 : ¬ v 34 := u13x0 (d3260 v h) (neg2 b88) b70 (neg2 b44) b47 b59 (neg2 b91) (neg2 b33) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b68 : v 68 := u4x3 h.g5.c1000 b32 b66 b34
  have b71 : ¬ v 71 := u4x3 h.g5.c1001 b32 b66 b34
  have b26 : v 26 := u4x1 h.g4.c878 b23 b59 (neg2 b68)
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b54 : ¬ v 54 := u12x3 (d2298 v h) (neg2 b69) (neg2 b30) (neg2 b26) (neg2 b24) (neg2 b12) b63 (neg2 b5) (neg2 b7) b6 b59 (neg2 b88)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b52 : ¬ v 52 := u8x0 (d2236 v h) b54 (neg2 b91) (neg2 b88) b47 (neg2 b48) (neg2 b44) b59
  exact u8x8 (d2230 v h) b52 b54 (neg2 b88) (neg2 b44) b59 (neg2 b48) b78 b63

theorem d3262 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 47 ∨ v 8 ∨ ¬ v 33 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b92 : ¬ v 92 := u9x0 (d3246 v h) b8 (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b49 : ¬ v 49 := u10x0 (d3254 v h) b47 b8 (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b45 : ¬ v 45 := u3x2 (d1790 v h) (neg2 b44) (neg2 b5)
  have b64 : v 64 := u4x2 h.g6.c1185 b45 b63 b49
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b88 : ¬ v 88 := u11x0 (d3261 v h) b32 b47 b8 (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b19 : ¬ v 19 := u12x1 (d3255 v h) (neg2 b89) b70 b45 b49 b59 (neg2 b91) (neg2 b33) b6 (neg2 b5) b63 (neg2 b7)
  exact u4x4 h.g4.c800 b16 b19 (neg2 b64) (neg2 b65)

theorem d3263 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 8 ∨ ¬ v 33 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b92 : ¬ v 92 := u9x0 (d3246 v h) b8 (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b49 : ¬ v 49 := u10x0 (d3254 v h) b47 b8 (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b45 : ¬ v 45 := u3x2 (d1790 v h) (neg2 b44) (neg2 b5)
  have b64 : v 64 := u4x2 h.g6.c1185 b45 b63 b49
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b32 : v 32 := u10x0 (d3262 v h) b47 b8 (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b31 : ¬ v 31 := u4x2 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b32)
  have b65 : ¬ v 65 := u6x2 (d2861 v h) (neg2 b18) (neg2 b32) b59 (neg2 b33) (neg2 b7)
  have b89 : ¬ v 89 := u2x0 h.g7.c1412 b65
  have b34 : v 34 := u4x2 h.g5.c973 b31 b63 b65
  have b70 : ¬ v 70 := u4x2 h.g5.c970 b31 b63 b65
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  exact u13x13 (d3260 v h) (neg2 b34) (neg2 b88) b70 (neg2 b44) b47 b59 (neg2 b91) (neg2 b33) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)

theorem d3264 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 49 ∨ v 34 ∨ ¬ v 47 ∨ ¬ v 91 ∨ v 8 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b35 : v 35 := u6x0 (d3243 v h) b34 b66 (neg2 b5) b63 (neg2 b7)
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b68 : v 68 := u4x3 h.g5.c1000 b32 b66 b34
  have b71 : ¬ v 71 := u4x3 h.g5.c1001 b32 b66 b34
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b45 : ¬ v 45 := u6x3 (d1596 v h) b59 b49 (neg2 b5) (neg2 b24) (neg2 b68)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b75 : ¬ v 75 := u2x1 (d2864 v h) (neg2 b69)
  have b26 : v 26 := u4x1 h.g4.c878 b23 b59 (neg2 b68)
  have b72 : ¬ v 72 := u3x0 (d2150 v h) (neg2 b30) (neg2 b29)
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b89 : ¬ v 89 := u5x3 (d2007 v h) b45 b75 b49 b63
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b54 : ¬ v 54 := u12x3 (d2298 v h) (neg2 b69) (neg2 b30) (neg2 b26) (neg2 b24) (neg2 b12) b63 (neg2 b5) (neg2 b7) b6 b59 (neg2 b88)
  have b73 : ¬ v 73 := u5x0 (d2227 v h) (neg2 b88) (neg2 b5) (neg2 b7) (neg2 b91)
  have b52 : ¬ v 52 := u7x2 (d2232 v h) (neg2 b60) b78 b54 (neg2 b88) b59 (neg2 b91)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b79 : ¬ v 79 := u3x1 h.g7.c1411 (neg2 b88) b52
  have b55 : v 55 := u5x2 (d1990 v h) b52 (neg2 b88) b63 b78
  have b41 : v 41 := u6x0 (d2660 v h) (neg2 b74) b63 (neg2 b7) (neg2 b5) b66
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b40 : ¬ v 40 := u4x0 h.g3.c544 (neg2 b41) (neg2 b47) (neg2 b48)
  have b51 : v 51 := u4x0 h.g6.c1283 b54 b59 (neg2 b80)
  have b37 : v 37 := u4x0 h.g5.c1067 b40 b59 (neg2 b74)
  exact u4x4 h.g3.c556 (neg2 b37) (neg2 b41) (neg2 b51) (neg2 b55)

theorem d3265 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 33 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b92 : ¬ v 92 := u9x0 (d3246 v h) b8 (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b47 : v 47 := u9x0 (d3263 v h) b8 (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b35 : v 35 := u6x0 (d3243 v h) b34 b66 (neg2 b5) b63 (neg2 b7)
  have b49 : ¬ v 49 := u4x3 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b47)
  have b32 : v 32 := u12x0 (d3264 v h) b49 b34 (neg2 b47) (neg2 b91) b8 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b30 : ¬ v 30 := u3x2 (d1779 v h) (neg2 b7) (neg2 b32)
  have b31 : ¬ v 31 := u4x2 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b32)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b71 : ¬ v 71 := u4x3 h.g5.c974 b31 b63 b34
  have b65 : v 65 := u4x3 h.g5.c973 b31 b63 b34
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b18 : ¬ v 18 := u6x0 (d2861 v h) (neg2 b32) (neg2 b65) b59 (neg2 b33) (neg2 b7)
  have b88 : ¬ v 88 := u3x0 h.g7.c1408 (neg2 b70) b31
  have b64 : ¬ v 64 := u4x2 (d1911 v h) b18 b90 (neg2 b65)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b45 : v 45 := u4x0 h.g6.c1185 b63 b64 b49
  have b39 : ¬ v 39 := u9x0 (d2924 v h) b64 b31 (neg2 b91) (neg2 b89) b69 b63 (neg2 b7) (neg2 b5)
  have b74 : ¬ v 74 := u6x0 (d2925 v h) b59 (neg2 b89) (neg2 b45) (neg2 b47) (neg2 b5)
  have b68 : ¬ v 68 := u6x0 (d2679 v h) (neg2 b45) b49 (neg2 b89) b59 (neg2 b5)
  have b12 : v 12 := u3x1 (d1870 v h) b68 b8
  exact u5x5 (d2888 v h) b39 b74 (neg2 b12) b68 (neg2 b91)

theorem d3266 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 44 ∨ v 61 ∨ ¬ v 65 ∨ v 59 ∨ v 32 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b45 : ¬ v 45 := u3x2 (d1790 v h) (neg2 b44) (neg2 b5)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b39 : ¬ v 39 := u6x0 (d3097 v h) b59 (neg2 b18) (neg2 b65) (neg2 b7) b61
  have b19 : v 19 := u4x1 h.g4.c797 b16 b59 (neg2 b65)
  have b42 : v 42 := u6x1 (d3234 v h) b39 (neg2 b44) (neg2 b92) b66 (neg2 b48)
  have b37 : ¬ v 37 := u4x0 h.g3.c536 (neg2 b42) (neg2 b44) (neg2 b49)
  have b73 : v 73 := u9x1 (d3248 v h) (neg2 b42) (neg2 b44) (neg2 b49) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b40 : v 40 := u4x1 h.g5.c1069 b37 (neg2 b73) b61
  have b35 : ¬ v 35 := u9x4 (d2649 v h) (neg2 b33) (neg2 b42) (neg2 b73) b45 b61 (neg2 b49) b59 b6
  have b69 : v 69 := u11x8 (d2402 v h) b32 (neg2 b44) b61 (neg2 b42) (neg2 b40) (neg2 b49) (neg2 b19) (neg2 b18) b66 (neg2 b92)
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  exact u4x4 h.g2.c493 (neg2 b30) (neg2 b34) (neg2 b44) (neg2 b48)

theorem d3267 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 49 ∨ v 6 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  exact u3x3 (d1863 v h) b14 b12 b6

theorem d3268 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 59 ∨ v 32 ∨ v 47 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b43 : ¬ v 43 := u4x0 (d3267 v h) (neg2 b49) b6 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b44 : v 44 := u4x0 h.g6.c1174 b47 b59 b61
  have b45 : ¬ v 45 := u3x2 (d1790 v h) (neg2 b44) (neg2 b5)
  have b46 : ¬ v 46 := u3x2 (d1791 v h) (neg2 b44) (neg2 b7)
  have b92 : ¬ v 92 := u14x0 (d3266 v h) (neg2 b44) b61 (neg2 b65) b59 b32 (neg2 b49) (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  exact u3x3 h.g8.c1435 (neg2 b91) (neg2 b76) b46

theorem d3269 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 92 ∨ v 89 ∨ v 59 ∨ v 47 ∨ v 75 ∨ v 6 ∨ v 87 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b44 : v 44 := u6x5 (d1517 v h) b59 b45 b6 b47 b87
  have b76 : ¬ v 76 := u6x2 (d2414 v h) b45 b89 (neg2 b7) b47 (neg2 b92)
  have b46 : ¬ v 46 := u3x2 (d1791 v h) (neg2 b44) (neg2 b7)
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  exact u3x3 h.g8.c1443 (neg2 b92) (neg2 b77) b46

theorem d3270 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 89 ∨ v 59 ∨ v 32 ∨ v 47 ∨ v 75 ∨ ¬ v 49 ∨ ¬ v 8 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b45 : v 45 := u9x0 (d3269 v h) (neg2 b92) b89 b59 b47 b75 b6 b87 (neg2 b7)
  have b61 : v 61 := u6x2 (d2378 v h) (neg2 b45) b47 (neg2 b92) (neg2 b7) (neg2 b5)
  have b12 : v 12 := u5x3 (d2308 v h) (neg2 b61) (neg2 b5) (neg2 b7) (neg2 b92)
  have b35 : v 35 := u5x0 (d3082 v h) b32 (neg2 b12) b66 (neg2 b92)
  have b31 : ¬ v 31 := u4x0 h.g2.c498 (neg2 b35) (neg2 b45) (neg2 b49)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b52 : v 52 := u8x0 (d2286 v h) b78 (neg2 b92) b63 b6 (neg2 b8) (neg2 b7) (neg2 b88)
  have b53 : v 53 := u7x0 (d2417 v h) b78 b66 (neg2 b88) (neg2 b49) (neg2 b45) (neg2 b92)
  exact u4x4 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b52) (neg2 b53)

theorem d3271 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 32 ∨ v 47 ∨ ¬ v 49 ∨ ¬ v 8 ∨ ¬ v 33 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b43 : ¬ v 43 := u4x0 (d3267 v h) (neg2 b49) b6 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u12x0 (d3268 v h) b59 b32 b47 (neg2 b49) (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b92 : ¬ v 92 := u13x0 (d3270 v h) b89 b59 b32 b47 b75 (neg2 b49) (neg2 b8) b66 b6 (neg2 b5) b63 (neg2 b7)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b44 : v 44 := u8x0 (d2296 v h) b47 (neg2 b91) b75 (neg2 b5) (neg2 b7) b6 b59
  have b34 : v 34 := u9x0 (d3249 v h) b70 b32 (neg2 b44) (neg2 b49) b66 (neg2 b5) b63 (neg2 b7)
  exact u13x13 (d3260 v h) (neg2 b34) (neg2 b88) b70 (neg2 b44) b47 b59 (neg2 b91) (neg2 b33) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)

theorem d3272 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 14 ∨ v 61 ∨ v 32 ∨ v 47 ∨ v 75 ∨ ¬ v 49 ∨ ¬ v 8 ∨ ¬ v 33 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b46 : ¬ v 46 := u4x2 h.g1.c249 (neg2 b8) (neg2 b14) (neg2 b49)
  have b12 : ¬ v 12 := u4x0 h.g1.c252 (neg2 b14) (neg2 b48) (neg2 b49)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b44 : v 44 := u4x0 h.g6.c1177 b47 (neg2 b76) b61
  have b11 : ¬ v 11 := u3x1 (d1793 v h) (neg2 b44) (neg2 b48)
  have b35 : v 35 := u15x1 (d3080 v h) b32 (neg2 b89) (neg2 b14) (neg2 b65) (neg2 b44) b47 (neg2 b49) b66 b61 (neg2 b7) (neg2 b5) (neg2 b33) (neg2 b92) b63
  have b39 : v 39 := u12x2 (d3236 v h) (neg2 b14) (neg2 b35) (neg2 b49) b77 b47 b61 (neg2 b92) (neg2 b33) b66 b87 (neg2 b48)
  have b36 : ¬ v 36 := u3x0 (d1821 v h) (neg2 b39) (neg2 b8)
  have b38 : ¬ v 38 := u4x2 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b39)
  have b19 : ¬ v 19 := u7x1 (d3235 v h) (neg2 b39) (neg2 b18) (neg2 b89) b61 (neg2 b5) (neg2 b7)
  have b64 : v 64 := u13x7 (d2586 v h) b38 (neg2 b33) (neg2 b35) (neg2 b49) b75 b36 (neg2 b92) b63 b12 b11 (neg2 b7) b87
  exact u4x4 h.g4.c800 b16 b19 (neg2 b64) (neg2 b65)

theorem d3273 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 45 ∨ ¬ v 91 ∨ ¬ v 89 ∨ ¬ v 65 ∨ v 61 ∨ ¬ v 49 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b31 : ¬ v 31 := u4x0 h.g2.c497 (neg2 b34) (neg2 b45) (neg2 b48)
  have b35 : ¬ v 35 := u4x1 h.g2.c504 (neg2 b34) (neg2 b48) (neg2 b49)
  have b69 : v 69 := u5x3 (d1998 v h) b31 (neg2 b89) b35 b63
  have b19 : v 19 := u6x1 (d3037 v h) b35 b31 (neg2 b89) (neg2 b65) b63
  have b64 : v 64 := u4x2 h.g5.c969 b31 b63 b35
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b18 : v 18 := u4x0 h.g4.c809 b66 (neg2 b64) (neg2 b65)
  have b72 : ¬ v 72 := u3x0 (d2150 v h) (neg2 b30) (neg2 b29)
  have b39 : ¬ v 39 := u7x0 (d3235 v h) (neg2 b19) (neg2 b18) (neg2 b89) b61 (neg2 b5) (neg2 b7)
  exact u7x7 (d2463 v h) b39 (neg2 b45) (neg2 b48) b72 b66 (neg2 b89) (neg2 b91)

theorem d3274 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 47 ∨ ¬ v 49 ∨ ¬ v 8 ∨ ¬ v 33 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b43 : ¬ v 43 := u4x0 (d3267 v h) (neg2 b49) b6 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b59 : v 59 := u12x0 (d3271 v h) b32 b47 (neg2 b49) (neg2 b8) (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : ¬ v 88 := u3x0 h.g7.c1406 (neg2 b59) b6
  have b61 : ¬ v 61 := u3x0 (d1859 v h) (neg2 b59) b6
  have b14 : v 14 := u4x3 h.g3.c702 b6 b63 (neg2 b59)
  have b65 : v 65 := u3x0 (d1858 v h) (neg2 b59) b6
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b46 : ¬ v 46 := u4x2 h.g1.c249 (neg2 b8) (neg2 b14) (neg2 b49)
  have b92 : ¬ v 92 := u16x0 (d3272 v h) (neg2 b89) (neg2 b65) (neg2 b14) b61 b32 b47 b75 (neg2 b49) (neg2 b8) (neg2 b33) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b45 : v 45 := u3x2 h.g7.c1418 (neg2 b89) (neg2 b77)
  have b34 : ¬ v 34 := u12x0 (d3273 v h) (neg2 b45) (neg2 b91) (neg2 b89) (neg2 b65) b61 (neg2 b49) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b35 : v 35 := u6x0 (d3243 v h) b34 b66 (neg2 b5) b63 (neg2 b7)
  have b71 : ¬ v 71 := u4x3 h.g5.c1001 b32 b66 b34
  have b29 : ¬ v 29 := u3x2 (d1818 v h) (neg2 b14) (neg2 b35)
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  exact u2x2 (d1875 v h) (neg2 b69) b29

theorem d3275 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 59 ∨ v 31 ∨ ¬ v 32 ∨ ¬ v 8 ∨ ¬ v 33 ∨ v 90 ∨ v 6 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b29 : ¬ v 29 := u3x2 (d1815 v h) (neg2 b8) (neg2 b32)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b18 : ¬ v 18 := u6x0 (d2861 v h) (neg2 b32) (neg2 b65) b59 (neg2 b33) (neg2 b7)
  have b14 : ¬ v 14 := u4x1 h.g0.c207 (neg2 b8) (neg2 b32) (neg2 b35)
  have b64 : ¬ v 64 := u4x2 (d1911 v h) b18 b90 (neg2 b65)
  exact u3x3 (d1857 v h) b14 b64 b6

theorem d3276 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 32 ∨ ¬ v 8 ∨ ¬ v 33 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b31 : ¬ v 31 := u4x2 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b32)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u10x0 (d3275 v h) b59 b31 (neg2 b32) (neg2 b8) (neg2 b33) b90 b6 b63 (neg2 b7)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b12 : ¬ v 12 := u7x2 (d3092 v h) (neg2 b32) (neg2 b88) (neg2 b7) (neg2 b5) b63 (neg2 b8)
  have b65 : v 65 := u3x1 (d1861 v h) b12 b6
  have b18 : ¬ v 18 := u6x0 (d2861 v h) (neg2 b32) (neg2 b65) b59 (neg2 b33) (neg2 b7)
  exact u4x4 h.g4.c809 b18 b66 (neg2 b64) (neg2 b65)

theorem d3277 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 8 ∨ ¬ v 33 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b29 : ¬ v 29 := u3x2 (d1815 v h) (neg2 b8) (neg2 b32)
  have b31 : ¬ v 31 := u4x2 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b32)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b59 : v 59 := u9x0 (d3276 v h) (neg2 b32) (neg2 b8) (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7)
  have b88 : ¬ v 88 := u3x0 h.g7.c1406 (neg2 b59) b6
  have b14 : v 14 := u4x3 h.g3.c702 b6 b63 (neg2 b59)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b35 : ¬ v 35 := u4x3 h.g0.c207 (neg2 b8) (neg2 b14) (neg2 b32)
  exact u5x5 (d1998 v h) b31 (neg2 b89) b35 b69 b63

theorem d3278 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 49 ∨ ¬ v 48 ∨ ¬ v 8 ∨ ¬ v 33 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b47 : v 47 := u11x1 (d3274 v h) b32 (neg2 b49) (neg2 b8) (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  exact u6x6 (d3243 v h) b35 b34 b66 (neg2 b5) b63 (neg2 b7)

theorem d3279 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 19 ∨ v 39 ∨ ¬ v 18 ∨ ¬ v 75 ∨ v 61 ∨ v 59 ∨ v 32 ∨ ¬ v 8 ∨ ¬ v 33 ∨ v 66 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b35 : v 35 := u5x1 (d3041 v h) b32 b69 b66 (neg2 b92)
  have b54 : ¬ v 54 := u8x0 (d2852 v h) (neg2 b19) b78 (neg2 b35) b66 (neg2 b18) (neg2 b92) (neg2 b33)
  have b42 : v 42 := u5x1 (d2396 v h) b39 b66 b72 (neg2 b92)
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b56 : v 56 := u7x0 (d2540 v h) (neg2 b7) (neg2 b8) b61 b54 (neg2 b92) (neg2 b75)
  have b51 : v 51 := u4x0 h.g6.c1282 b54 b59 b61
  have b40 : ¬ v 40 := u4x2 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b42)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b37 : ¬ v 37 := u4x0 h.g3.c557 (neg2 b42) (neg2 b51) (neg2 b56)
  exact u4x4 h.g5.c1069 b37 b40 (neg2 b73) b61

theorem d3280 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 44 ∨ v 59 ∨ v 49 ∨ ¬ v 8 ∨ ¬ v 33 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b45 : ¬ v 45 := u3x2 (d1790 v h) (neg2 b44) (neg2 b5)
  have b64 : v 64 := u4x2 h.g6.c1185 b45 b63 b49
  have b32 : ¬ v 32 := u8x0 (d3277 v h) (neg2 b8) (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b18 : v 18 := u4x0 h.g4.c809 b66 (neg2 b64) (neg2 b65)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b39 : ¬ v 39 := u6x0 (d3097 v h) b59 (neg2 b18) (neg2 b65) (neg2 b7) b61
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b92 : ¬ v 92 := u12x0 (d3279 v h) (neg2 b19) b39 (neg2 b18) (neg2 b75) b61 b59 b32 (neg2 b8) (neg2 b33) b66 (neg2 b7)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  exact u12x12 (d3255 v h) (neg2 b89) (neg2 b19) b70 b45 b49 b59 (neg2 b91) (neg2 b33) b6 (neg2 b5) b63 (neg2 b7)

theorem d3281 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 89 ∨ v 59 ∨ v 47 ∨ v 49 ∨ ¬ v 8 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b46 : ¬ v 46 := u3x2 (d1791 v h) (neg2 b44) (neg2 b7)
  have b67 : v 67 := u4x2 h.g6.c1212 b46 b66 b49
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b45 : ¬ v 45 := u3x2 (d1790 v h) (neg2 b44) (neg2 b5)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b12 : ¬ v 12 := u6x0 (d2452 v h) b49 (neg2 b48) (neg2 b92) b66 (neg2 b8)
  have b75 : v 75 := u9x5 (d3269 v h) b45 (neg2 b92) b89 b59 b47 b6 b87 (neg2 b7)
  have b61 : ¬ v 61 := u5x0 (d2308 v h) (neg2 b5) (neg2 b7) b12 (neg2 b92)
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b52 : ¬ v 52 := u6x0 (d2292 v h) (neg2 b26) b61 (neg2 b24) (neg2 b5) b59
  exact u8x8 (d2286 v h) b52 b78 (neg2 b92) b63 b6 (neg2 b8) (neg2 b7) (neg2 b88)

theorem d3282 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 47 ∨ ¬ v 8 ∨ ¬ v 33 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b32 : ¬ v 32 := u8x0 (d3277 v h) (neg2 b8) (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7)
  have b49 : ¬ v 49 := u10x1 (d3278 v h) b32 (neg2 b48) (neg2 b8) (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b45 : ¬ v 45 := u3x2 (d1790 v h) (neg2 b44) (neg2 b5)
  have b46 : ¬ v 46 := u3x2 (d1791 v h) (neg2 b44) (neg2 b7)
  have b64 : v 64 := u4x2 h.g6.c1185 b45 b63 b49
  have b76 : ¬ v 76 := u4x2 h.g6.c1188 b45 b63 b49
  have b67 : v 67 := u4x2 h.g6.c1212 b46 b66 b49
  have b89 : ¬ v 89 := u11x0 (d3280 v h) (neg2 b44) b59 b49 (neg2 b8) (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b92 : ¬ v 92 := u12x0 (d3281 v h) b89 b59 b47 b49 (neg2 b8) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b34 : ¬ v 34 := u13x0 (d3260 v h) (neg2 b88) b70 (neg2 b44) b47 b59 (neg2 b91) (neg2 b33) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b68 : v 68 := u4x3 h.g5.c1000 b32 b66 b34
  have b71 : ¬ v 71 := u4x3 h.g5.c1001 b32 b66 b34
  have b26 : v 26 := u4x1 h.g4.c878 b23 b59 (neg2 b68)
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b31 : ¬ v 31 := u4x2 h.g1.c391 (neg2 b24) (neg2 b26) (neg2 b33)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b75 : ¬ v 75 := u2x1 (d2864 v h) (neg2 b69)
  have b65 : v 65 := u4x3 h.g5.c982 b31 (neg2 b69) b34
  have b72 : ¬ v 72 := u3x0 (d2150 v h) (neg2 b30) (neg2 b29)
  have b12 : v 12 := u10x2 (d2224 v h) (neg2 b44) (neg2 b8) (neg2 b48) b76 (neg2 b30) (neg2 b29) (neg2 b88) b47 b63
  have b19 : v 19 := u5x1 (d2216 v h) (neg2 b65) (neg2 b64) (neg2 b30) (neg2 b29)
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  exact u15x15 (d2231 v h) (neg2 b8) (neg2 b26) (neg2 b24) (neg2 b5) (neg2 b19) (neg2 b7) (neg2 b18) (neg2 b12) (neg2 b77) (neg2 b48) b72 (neg2 b29) b47 (neg2 b91) b63

theorem d3283 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 89 ∨ ¬ v 65 ∨ v 61 ∨ ¬ v 59 ∨ v 47 ∨ v 49 ∨ v 32 ∨ ¬ v 8 ∨ ¬ v 33 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b80 : ¬ v 80 := u5x0 (d2157 v h) (neg2 b7) (neg2 b92) (neg2 b5) (neg2 b89)
  have b45 : ¬ v 45 := u6x0 (d2378 v h) b47 b61 (neg2 b92) (neg2 b7) (neg2 b5)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b64 : v 64 := u4x2 h.g6.c1185 b45 b63 b49
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b19 : v 19 := u4x1 h.g4.c773 b15 (neg2 b64) (neg2 b65)
  have b53 : ¬ v 53 := u7x5 (d1483 v h) (neg2 b5) (neg2 b8) (neg2 b59) (neg2 b7) b78 (neg2 b92)
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b35 : v 35 := u5x1 (d3041 v h) b32 b69 b66 (neg2 b92)
  have b39 : ¬ v 39 := u7x0 (d3235 v h) (neg2 b19) (neg2 b18) (neg2 b89) b61 (neg2 b5) (neg2 b7)
  have b56 : v 56 := u5x1 (d2415 v h) b53 b78 b66 (neg2 b92)
  have b54 : ¬ v 54 := u8x0 (d2852 v h) (neg2 b19) b78 (neg2 b35) b66 (neg2 b18) (neg2 b92) (neg2 b33)
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b42 : v 42 := u6x1 (d3234 v h) b39 (neg2 b44) (neg2 b92) b66 (neg2 b48)
  have b51 : v 51 := u4x0 h.g7.c1285 b54 (neg2 b79) b61
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b40 : ¬ v 40 := u4x2 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b42)
  have b37 : ¬ v 37 := u4x0 h.g3.c557 (neg2 b42) (neg2 b51) (neg2 b56)
  exact u4x4 h.g5.c1069 b37 b40 (neg2 b73) b61

theorem d3284 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 70 ∨ ¬ v 91 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 14 ∨ v 61 ∨ v 49 ∨ ¬ v 8 ∨ ¬ v 33 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b64 : v 64 := u4x2 h.g6.c1185 b45 b63 b49
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b18 : v 18 := u4x0 h.g4.c809 b66 (neg2 b64) (neg2 b65)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b11 : ¬ v 11 := u3x1 (d1793 v h) (neg2 b44) (neg2 b48)
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b39 : ¬ v 39 := u7x0 (d3235 v h) (neg2 b19) (neg2 b18) (neg2 b89) b61 (neg2 b5) (neg2 b7)
  have b31 : v 31 := u3x2 h.g7.c1416 (neg2 b89) (neg2 b71)
  have b73 : ¬ v 73 := u3x1 h.g8.c1434 (neg2 b91) b39
  have b24 : ¬ v 24 := u6x0 (d3210 v h) (neg2 b31) (neg2 b33) (neg2 b67) b61 (neg2 b5)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b38 : v 38 := u3x2 h.g7.c1417 (neg2 b89) (neg2 b74)
  exact u9x9 (d2565 v h) b68 (neg2 b14) (neg2 b8) b39 b11 b12 (neg2 b89) (neg2 b38) (neg2 b75)

theorem d3285 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 72 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  exact u3x3 (d2150 v h) (neg2 b72) (neg2 b30) (neg2 b29)

theorem d3286 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 45 ∨ ¬ v 89 ∨ v 32 ∨ v 66 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b31 : v 31 := u3x2 h.g7.c1416 (neg2 b89) (neg2 b71)
  have b34 : v 34 := u4x2 h.g5.c1001 b32 b66 (neg2 b71)
  exact u4x4 h.g2.c497 (neg2 b31) (neg2 b34) (neg2 b45) (neg2 b48)

theorem d3287 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 8 ∨ ¬ v 33 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b32 : ¬ v 32 := u8x0 (d3277 v h) (neg2 b8) (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7)
  have b49 : ¬ v 49 := u10x1 (d3278 v h) b32 (neg2 b48) (neg2 b8) (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b59 : v 59 := u10x0 (d3282 v h) b47 (neg2 b8) (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : ¬ v 88 := u3x0 h.g7.c1406 (neg2 b59) b6
  have b61 : ¬ v 61 := u3x0 (d1859 v h) (neg2 b59) b6
  have b14 : v 14 := u4x3 h.g3.c702 b6 b63 (neg2 b59)
  have b65 : v 65 := u3x0 (d1858 v h) (neg2 b59) b6
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b92 : ¬ v 92 := u15x0 (d3283 v h) (neg2 b89) (neg2 b65) b61 (neg2 b59) b47 b49 b32 (neg2 b8) (neg2 b33) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b45 : v 45 := u15x0 (d3284 v h) b70 (neg2 b91) (neg2 b89) (neg2 b65) (neg2 b14) b61 b49 (neg2 b8) (neg2 b33) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b71 : ¬ v 71 := u6x0 (d3286 v h) (neg2 b45) (neg2 b89) b32 b66 (neg2 b48)
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b64 : v 64 := u6x0 (d1709 v h) (neg2 b91) b32 b63 (neg2 b69) (neg2 b29)
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b19 : v 19 := u5x1 (d2216 v h) (neg2 b65) (neg2 b64) (neg2 b30) (neg2 b29)
  have b39 : v 39 := u7x0 (d2463 v h) (neg2 b45) (neg2 b48) b72 b66 (neg2 b89) (neg2 b91)
  have b18 : ¬ v 18 := u7x2 (d3235 v h) (neg2 b39) (neg2 b19) (neg2 b89) b61 (neg2 b5) (neg2 b7)
  exact u4x4 h.g4.c809 b18 b66 (neg2 b64) (neg2 b65)

theorem d3288 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 47 ∨ v 49 ∨ v 32 ∨ ¬ v 33 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b71 : ¬ v 71 := u4x3 h.g5.c1001 b32 b66 b34
  have b68 : v 68 := u4x3 h.g5.c1000 b32 b66 b34
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b92 : ¬ v 92 := u10x3 (d3245 v h) (neg2 b89) (neg2 b47) b61 (neg2 b33) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b26 : v 26 := u4x1 h.g4.c880 b23 (neg2 b67) b61
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b45 : ¬ v 45 := u4x2 h.g2.c433 (neg2 b24) (neg2 b26) (neg2 b47)
  have b75 : ¬ v 75 := u2x1 (d2864 v h) (neg2 b69)
  exact u5x5 (d2007 v h) b45 b75 b49 (neg2 b89) b63

theorem d3289 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 88 ∨ v 71 ∨ ¬ v 35 ∨ v 49 ∨ ¬ v 8 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b12 : ¬ v 12 := u6x0 (d2452 v h) b49 (neg2 b48) (neg2 b92) b66 (neg2 b8)
  have b14 : v 14 := u3x0 (d1863 v h) b12 b6
  have b29 : ¬ v 29 := u3x2 (d1818 v h) (neg2 b14) (neg2 b35)
  have b31 : ¬ v 31 := u8x0 (d2288 v h) (neg2 b92) (neg2 b14) (neg2 b8) b66 (neg2 b5) (neg2 b7) (neg2 b88)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d3290 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b8 : v 8 := u8x0 (d3265 v h) (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b32 : ¬ v 32 := u8x0 (d3277 v h) (neg2 b8) (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7)
  have b49 : ¬ v 49 := u10x1 (d3278 v h) b32 (neg2 b48) (neg2 b8) (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7)
  have b47 : v 47 := u9x0 (d3287 v h) (neg2 b8) (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b35 : v 35 := u6x0 (d3243 v h) b34 b66 (neg2 b5) b63 (neg2 b7)
  have b68 : v 68 := u4x3 h.g5.c1000 b32 b66 b34
  have b71 : ¬ v 71 := u4x3 h.g5.c1001 b32 b66 b34
  have b89 : ¬ v 89 := u11x0 (d3288 v h) (neg2 b47) b49 b32 (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b92 : ¬ v 92 := u11x0 (d3289 v h) (neg2 b88) b71 (neg2 b35) b49 (neg2 b8) b66 b6 (neg2 b5) (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b73 : ¬ v 73 := u5x0 (d2227 v h) (neg2 b88) (neg2 b5) (neg2 b7) (neg2 b91)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b75 : ¬ v 75 := u2x1 (d2864 v h) (neg2 b69)
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b26 : v 26 := u4x1 h.g4.c878 b23 b59 (neg2 b68)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b12 : v 12 := u7x1 (d2144 v h) (neg2 b35) (neg2 b60) (neg2 b30) (neg2 b8) (neg2 b5) (neg2 b29)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b65 : v 65 := u4x3 h.g5.c982 b31 (neg2 b69) b34
  have b54 : ¬ v 54 := u12x3 (d2298 v h) (neg2 b69) (neg2 b30) (neg2 b26) (neg2 b24) (neg2 b12) b63 (neg2 b5) (neg2 b7) b6 b59 (neg2 b88)
  have b41 : v 41 := u6x0 (d2660 v h) (neg2 b74) b63 (neg2 b7) (neg2 b5) b66
  have b19 : v 19 := u6x0 (d2106 v h) b15 b59 (neg2 b91) (neg2 b18) (neg2 b65)
  have b52 : ¬ v 52 := u7x2 (d2232 v h) (neg2 b60) b78 b54 (neg2 b88) b59 (neg2 b91)
  have b40 : ¬ v 40 := u4x0 h.g3.c544 (neg2 b41) (neg2 b47) (neg2 b48)
  have b55 : v 55 := u5x2 (d1990 v h) b52 (neg2 b88) b63 b78
  have b51 : v 51 := u18x1 (d2295 v h) b52 (neg2 b8) (neg2 b19) (neg2 b18) (neg2 b68) (neg2 b12) (neg2 b5) (neg2 b7) b6 b63 b72 b75 b78 b87 (neg2 b29) b59 (neg2 b88)
  have b37 : v 37 := u4x0 h.g5.c1067 b40 b59 (neg2 b74)
  exact u4x4 h.g3.c556 (neg2 b37) (neg2 b41) (neg2 b51) (neg2 b55)

theorem d3291 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 47 ∨ ¬ v 89 ∨ v 32 ∨ v 75 ∨ ¬ v 49 ∨ v 33 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b44 : ¬ v 44 := u11x1 (d3139 v h) b32 b47 (neg2 b49) b6 (neg2 b7) (neg2 b5) (neg2 b89) b33 (neg2 b92) b63
  have b45 : ¬ v 45 := u6x0 (d2378 v h) b47 b61 (neg2 b92) (neg2 b7) (neg2 b5)
  have b76 : ¬ v 76 := u4x2 h.g6.c1177 b44 b47 b61
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d3292 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 89 ∨ v 32 ∨ v 8 ∨ ¬ v 49 ∨ v 33 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b43 : ¬ v 43 := u4x0 (d3267 v h) (neg2 b49) b6 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b92 : ¬ v 92 := u11x0 (d3291 v h) b47 (neg2 b89) b32 b75 (neg2 b49) b33 b6 (neg2 b5) b63 (neg2 b7)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b44 : v 44 := u8x0 (d2296 v h) b47 (neg2 b91) b75 (neg2 b5) (neg2 b7) b6 b59
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b34 : v 34 := u9x0 (d3249 v h) b70 b32 (neg2 b44) (neg2 b49) b66 (neg2 b5) b63 (neg2 b7)
  exact u4x4 h.g2.c493 (neg2 b30) (neg2 b34) (neg2 b44) (neg2 b48)

theorem d3293 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 30 ∨ ¬ v 92 ∨ ¬ v 47 ∨ v 61 ∨ ¬ v 89 ∨ v 32 ∨ ¬ v 49 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b39 : ¬ v 39 := u6x0 (d3097 v h) b59 (neg2 b18) (neg2 b65) (neg2 b7) b61
  have b19 : v 19 := u4x1 h.g4.c797 b16 b59 (neg2 b65)
  have b26 : v 26 := u4x1 h.g4.c878 b23 b59 (neg2 b68)
  have b29 : ¬ v 29 := u10x9 (d2158 v h) (neg2 b7) (neg2 b49) (neg2 b92) b61 (neg2 b19) b59 (neg2 b47) (neg2 b5) (neg2 b89)
  have b52 : ¬ v 52 := u6x0 (d2292 v h) (neg2 b26) b61 (neg2 b24) (neg2 b5) b59
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b35 : v 35 := u5x1 (d3041 v h) b32 b69 b66 (neg2 b92)
  have b56 : ¬ v 56 := u7x0 (d2897 v h) b59 (neg2 b30) (neg2 b35) b61 (neg2 b49) (neg2 b47)
  have b78 : v 78 := u5x4 (d2004 v h) b52 b56 (neg2 b89) b63
  have b72 : ¬ v 72 := u2x1 (d1616 v h) (neg2 b78)
  have b40 : v 40 := u11x4 (d2399 v h) b32 b61 (neg2 b89) (neg2 b5) (neg2 b49) (neg2 b47) (neg2 b7) (neg2 b78) b66 (neg2 b92)
  have b42 : v 42 := u5x1 (d2396 v h) b39 b66 b72 (neg2 b92)
  exact u4x4 h.g3.c545 (neg2 b40) (neg2 b42) (neg2 b47) (neg2 b49)

theorem d3294 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 14 ∨ ¬ v 30 ∨ ¬ v 92 ∨ ¬ v 47 ∨ v 61 ∨ ¬ v 89 ∨ ¬ v 49 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b80 : ¬ v 80 := u5x0 (d2157 v h) (neg2 b7) (neg2 b92) (neg2 b5) (neg2 b89)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b19 : v 19 := u6x1 (d3037 v h) b35 b31 (neg2 b89) (neg2 b65) b63
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  exact u12x12 (d2152 v h) (neg2 b7) (neg2 b79) b72 (neg2 b49) (neg2 b19) b63 (neg2 b92) b61 (neg2 b47) (neg2 b5) (neg2 b89) (neg2 b29)

theorem d3295 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 39 ∨ ¬ v 35 ∨ ¬ v 30 ∨ ¬ v 92 ∨ ¬ v 47 ∨ v 61 ∨ ¬ v 89 ∨ ¬ v 49 ∨ v 66 ∨ ¬ v 5 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b40 : v 40 := u10x0 (d2398 v h) (neg2 b89) (neg2 b30) (neg2 b35) (neg2 b5) b66 b72 (neg2 b92) (neg2 b7) b61
  have b42 : v 42 := u5x1 (d2396 v h) b39 b66 b72 (neg2 b92)
  exact u4x4 h.g3.c545 (neg2 b40) (neg2 b42) (neg2 b47) (neg2 b49)

theorem d3296 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 35 ∨ ¬ v 30 ∨ ¬ v 92 ∨ ¬ v 47 ∨ v 61 ∨ ¬ v 89 ∨ ¬ v 49 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b80 : ¬ v 80 := u5x0 (d2157 v h) (neg2 b7) (neg2 b92) (neg2 b5) (neg2 b89)
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b56 : ¬ v 56 := u7x0 (d2901 v h) (neg2 b79) (neg2 b30) (neg2 b35) b61 (neg2 b49) (neg2 b47)
  have b52 : v 52 := u5x0 (d2004 v h) b56 (neg2 b89) b63 b78
  have b53 : v 53 := u5x0 (d2415 v h) b56 b78 b66 (neg2 b92)
  exact u4x4 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b52) (neg2 b53)

theorem d3297 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 47 ∨ v 61 ∨ ¬ v 89 ∨ v 32 ∨ v 8 ∨ ¬ v 49 ∨ v 33 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b30 : v 30 := u4x0 (d2979 v h) b71 b61 b33
  have b59 : v 59 := u12x0 (d3293 v h) (neg2 b30) (neg2 b92) (neg2 b47) b61 (neg2 b89) b32 (neg2 b49) b66 (neg2 b5) b63 (neg2 b7)
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b69 : ¬ v 69 := u11x0 (d3294 v h) (neg2 b14) (neg2 b30) (neg2 b92) (neg2 b47) b61 (neg2 b89) (neg2 b49) (neg2 b5) b63 (neg2 b7)
  have b35 : v 35 := u5x1 (d3041 v h) b32 b69 b66 (neg2 b92)
  have b78 : v 78 := u12x0 (d3296 v h) (neg2 b35) (neg2 b30) (neg2 b92) (neg2 b47) b61 (neg2 b89) (neg2 b49) b66 (neg2 b5) b63 (neg2 b7)
  have b72 : ¬ v 72 := u2x1 (d1616 v h) (neg2 b78)
  have b40 : v 40 := u11x4 (d2399 v h) b32 b61 (neg2 b89) (neg2 b5) (neg2 b49) (neg2 b47) (neg2 b7) (neg2 b78) b66 (neg2 b92)
  have b39 : v 39 := u12x1 (d3295 v h) b72 (neg2 b35) (neg2 b30) (neg2 b92) (neg2 b47) b61 (neg2 b89) (neg2 b49) b66 (neg2 b5) (neg2 b7)
  have b41 : ¬ v 41 := u4x1 h.g3.c544 (neg2 b40) (neg2 b47) (neg2 b48)
  have b42 : ¬ v 42 := u4x1 h.g3.c545 (neg2 b40) (neg2 b47) (neg2 b49)
  have b38 : ¬ v 38 := u4x2 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b39)
  exact u4x4 h.g5.c1083 b38 b63 b41 b42

theorem d3298 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 32 ∨ v 8 ∨ ¬ v 49 ∨ v 33 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b43 : ¬ v 43 := u4x0 (d3267 v h) (neg2 b49) b6 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b47 : v 47 := u12x0 (d3292 v h) (neg2 b89) b32 b8 (neg2 b49) b33 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b92 : ¬ v 92 := u13x0 (d3297 v h) (neg2 b47) b61 (neg2 b89) b32 b8 (neg2 b49) b33 b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b64 : v 64 := u6x0 (d1709 v h) (neg2 b91) b32 b63 (neg2 b69) (neg2 b29)
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b18 : v 18 := u4x0 h.g4.c809 b66 (neg2 b64) (neg2 b65)
  have b46 : ¬ v 46 := u7x0 (d2301 v h) b6 (neg2 b5) (neg2 b65) (neg2 b18) (neg2 b7) b59
  have b39 : ¬ v 39 := u6x0 (d3097 v h) b59 (neg2 b18) (neg2 b65) (neg2 b7) b61
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b45 : ¬ v 45 := u7x1 (d2463 v h) b39 (neg2 b48) b72 b66 (neg2 b89) (neg2 b91)
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  exact u3x3 h.g7.c1418 (neg2 b89) (neg2 b77) b45

theorem d3299 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 47 ∨ v 89 ∨ v 8 ∨ v 75 ∨ v 6 ∨ ¬ v 5 ∨ v 87 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b45 : ¬ v 45 := u6x0 (d2378 v h) b47 b61 (neg2 b92) (neg2 b7) (neg2 b5)
  exact u9x9 (d3269 v h) b45 (neg2 b92) b89 b59 b47 b75 b6 b87 (neg2 b7)

theorem d3300 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 32 ∨ v 8 ∨ ¬ v 49 ∨ v 33 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u11x0 (d3298 v h) b32 b8 (neg2 b49) b33 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b43 : ¬ v 43 := u4x0 (d3267 v h) (neg2 b49) b6 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b92 : ¬ v 92 := u9x0 (d3299 v h) b47 b89 b8 b75 b6 (neg2 b5) b87 (neg2 b7)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b44 : v 44 := u8x0 (d2296 v h) b47 (neg2 b91) b75 (neg2 b5) (neg2 b7) b6 b59
  have b30 : v 30 := u4x0 (d2290 v h) b33 b70 b59
  have b34 : v 34 := u9x1 (d3253 v h) b32 (neg2 b44) (neg2 b49) (neg2 b91) b66 (neg2 b5) b63 (neg2 b7)
  exact u4x4 h.g2.c493 (neg2 b30) (neg2 b34) (neg2 b44) (neg2 b48)

theorem d3301 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ v 72 ∨ v 61 ∨ ¬ v 92 ∨ v 59 ∨ ¬ v 88 ∨ v 75 ∨ ¬ v 49 ∨ v 66 ∨ ¬ v 5 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b18 : v 18 := u4x0 h.g4.c809 b66 (neg2 b64) (neg2 b65)
  have b46 : ¬ v 46 := u6x0 (d2307 v h) (neg2 b5) (neg2 b7) (neg2 b65) (neg2 b92) b59
  have b39 : ¬ v 39 := u6x0 (d3097 v h) b59 (neg2 b18) (neg2 b65) (neg2 b7) b61
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b42 : v 42 := u5x1 (d2396 v h) b39 b66 b72 (neg2 b92)
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  exact u5x5 (d1566 v h) (neg2 b88) (neg2 b73) (neg2 b76) (neg2 b42) (neg2 b49)

theorem d3302 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 88 ∨ v 32 ∨ v 8 ∨ v 75 ∨ ¬ v 49 ∨ v 33 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b65 : ¬ v 65 := u11x0 (d3301 v h) b72 b61 (neg2 b92) b59 (neg2 b88) b75 (neg2 b49) b66 (neg2 b5) (neg2 b7)
  have b34 : v 34 := u4x2 h.g5.c973 b31 b63 b65
  have b12 : v 12 := u3x0 (d1861 v h) b65 b6
  exact u3x3 (d1817 v h) (neg2 b34) (neg2 b12) (neg2 b29)

theorem d3303 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 77 ∨ v 52 ∨ v 45 ∨ v 61 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 47 ∨ v 59 ∨ ¬ v 88 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b54 : ¬ v 54 := u7x5 (d1575 v h) (neg2 b77) b63 b52 b45 (neg2 b47) b78
  have b55 : v 55 := u5x2 (d1990 v h) b52 (neg2 b88) b63 b78
  have b41 : v 41 := u6x0 (d2660 v h) (neg2 b74) b63 (neg2 b7) (neg2 b5) b66
  have b51 : v 51 := u4x0 h.g6.c1282 b54 b59 b61
  have b40 : ¬ v 40 := u4x0 h.g3.c544 (neg2 b41) (neg2 b47) (neg2 b48)
  have b37 : ¬ v 37 := u4x0 h.g3.c556 (neg2 b41) (neg2 b51) (neg2 b55)
  exact u4x4 h.g5.c1067 b37 b40 b59 (neg2 b74)

theorem d3304 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 34 ∨ ¬ v 30 ∨ ¬ v 47 ∨ v 59 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b41 : v 41 := u6x0 (d2660 v h) (neg2 b74) b63 (neg2 b7) (neg2 b5) b66
  have b40 : ¬ v 40 := u4x0 h.g3.c544 (neg2 b41) (neg2 b47) (neg2 b48)
  have b37 : ¬ v 37 := u4x2 h.g2.c472 (neg2 b30) (neg2 b34) (neg2 b41)
  exact u4x4 h.g5.c1067 b37 b40 b59 (neg2 b74)

theorem d3305 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 30 ∨ v 70 ∨ ¬ v 91 ∨ ¬ v 47 ∨ v 59 ∨ ¬ v 88 ∨ v 75 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b73 : ¬ v 73 := u5x0 (d2227 v h) (neg2 b88) (neg2 b5) (neg2 b7) (neg2 b91)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b19 : v 19 := u4x1 h.g4.c796 b16 b59 b61
  have b26 : v 26 := u4x1 h.g4.c880 b23 (neg2 b67) b61
  have b46 : ¬ v 46 := u4x2 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b47)
  have b45 : ¬ v 45 := u4x2 h.g2.c433 (neg2 b24) (neg2 b26) (neg2 b47)
  have b52 : ¬ v 52 := u6x0 (d2292 v h) (neg2 b26) b61 (neg2 b24) (neg2 b5) b59
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b69 : ¬ v 69 := u15x0 (d3303 v h) (neg2 b77) b52 b45 b61 (neg2 b30) b73 (neg2 b47) b59 (neg2 b88) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b34 : v 34 := u4x2 h.g5.c974 b31 b63 (neg2 b71)
  have b74 : ¬ v 74 := u10x0 (d3304 v h) (neg2 b34) (neg2 b30) (neg2 b47) b59 b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b72 : v 72 := u3x0 h.g8.c1446 b73 b74
  have b78 : ¬ v 78 := u2x0 (d1616 v h) (neg2 b72)
  have b54 : ¬ v 54 := u7x5 (d1575 v h) (neg2 b77) b63 b52 b45 (neg2 b47) b78
  exact u9x9 (d2302 v h) b54 b78 (neg2 b88) (neg2 b60) (neg2 b34) (neg2 b91) b63 (neg2 b30) b59

theorem d3306 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 12 ∨ ¬ v 91 ∨ ¬ v 47 ∨ ¬ v 88 ∨ v 32 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b33 : ¬ v 33 := u7x0 (d3290 v h) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b30 : v 30 := u4x0 (d2290 v h) b33 b70 b59
  have b73 : ¬ v 73 := u5x0 (d2227 v h) (neg2 b88) (neg2 b5) (neg2 b7) (neg2 b91)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b68 : v 68 := u4x3 h.g5.c1000 b32 b66 b34
  have b41 : v 41 := u6x0 (d2660 v h) (neg2 b74) b63 (neg2 b7) (neg2 b5) b66
  have b26 : v 26 := u4x1 h.g4.c881 b23 (neg2 b67) (neg2 b68)
  have b40 : ¬ v 40 := u4x0 h.g3.c544 (neg2 b41) (neg2 b47) (neg2 b48)
  have b54 : ¬ v 54 := u12x3 (d2298 v h) (neg2 b69) (neg2 b30) (neg2 b26) (neg2 b24) (neg2 b12) b63 (neg2 b5) (neg2 b7) b6 b59 (neg2 b88)
  have b37 : v 37 := u4x0 h.g5.c1067 b40 b59 (neg2 b74)
  have b52 : ¬ v 52 := u7x2 (d2232 v h) (neg2 b60) b78 b54 (neg2 b88) b59 (neg2 b91)
  have b79 : ¬ v 79 := u3x1 h.g7.c1411 (neg2 b88) b52
  have b55 : v 55 := u5x2 (d1990 v h) b52 (neg2 b88) b63 b78
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b51 : ¬ v 51 := u4x2 h.g3.c556 (neg2 b37) (neg2 b41) (neg2 b55)
  exact u4x4 h.g6.c1283 b51 b54 b59 (neg2 b80)

theorem d3307 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 8 ∨ ¬ v 49 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b43 : ¬ v 43 := u4x0 (d3267 v h) (neg2 b49) b6 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b33 : ¬ v 33 := u7x0 (d3290 v h) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u11x0 (d3298 v h) b32 b8 (neg2 b49) b33 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b47 : v 47 := u11x0 (d3300 v h) b32 b8 (neg2 b49) b33 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b92 : ¬ v 92 := u12x0 (d3302 v h) (neg2 b88) b32 b8 b75 (neg2 b49) b33 b66 b6 (neg2 b5) b63 (neg2 b7)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b73 : ¬ v 73 := u5x0 (d2227 v h) (neg2 b88) (neg2 b5) (neg2 b7) (neg2 b91)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b30 : v 30 := u4x0 (d2290 v h) b33 b70 b59
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b61 : v 61 := u13x0 (d3305 v h) (neg2 b30) b70 (neg2 b91) (neg2 b47) b59 (neg2 b88) b75 b66 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b69 : ¬ v 69 := u12x0 (d3306 v h) (neg2 b12) (neg2 b91) (neg2 b47) (neg2 b88) b32 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b34 : v 34 := u4x2 h.g5.c974 b31 b63 (neg2 b71)
  have b74 : ¬ v 74 := u10x0 (d3304 v h) (neg2 b34) (neg2 b30) (neg2 b47) b59 b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b72 : v 72 := u3x0 h.g8.c1446 b73 b74
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b37 : v 37 := u2x1 (d1882 v h) (neg2 b72)
  have b78 : ¬ v 78 := u2x0 (d1616 v h) (neg2 b72)
  have b41 : ¬ v 41 := u3x0 (d1823 v h) (neg2 b12) (neg2 b36)
  have b38 : ¬ v 38 := u3x1 (d1784 v h) (neg2 b37) (neg2 b5)
  have b54 : v 54 := u9x0 (d2302 v h) b78 (neg2 b88) (neg2 b60) (neg2 b34) (neg2 b91) b63 (neg2 b30) b59
  have b65 : v 65 := u4x3 h.g5.c1090 b38 (neg2 b72) b41
  have b55 : ¬ v 55 := u4x3 h.g3.c586 (neg2 b47) (neg2 b48) (neg2 b54)
  have b56 : ¬ v 56 := u4x3 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b54)
  have b19 : v 19 := u4x1 h.g4.c797 b16 b59 (neg2 b65)
  exact u7x7 (d1905 v h) b66 (neg2 b19) (neg2 b64) b56 (neg2 b65) b55 (neg2 b54)

theorem d3308 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 49 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b33 : ¬ v 33 := u7x0 (d3290 v h) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b32 : v 32 := u9x0 (d3307 v h) b8 (neg2 b49) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b61 : v 61 := u6x1 (d3141 v h) (neg2 b32) b6 (neg2 b7) (neg2 b5) b33
  have b59 : ¬ v 59 := u4x2 h.g4.c728 b8 b66 (neg2 b61)
  have b89 : ¬ v 89 := u3x0 h.g7.c1414 (neg2 b61) b6
  have b88 : ¬ v 88 := u6x3 (d3224 v h) (neg2 b32) b33 b59 (neg2 b5) (neg2 b7)
  exact u3x3 h.g7.c1395 b87 b88 b89

theorem d3309 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 89 ∨ v 32 ∨ ¬ v 8 ∨ ¬ v 49 ∨ v 33 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b43 : ¬ v 43 := u4x0 (d3267 v h) (neg2 b49) b6 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b47 : v 47 := u11x1 (d3291 v h) (neg2 b92) (neg2 b89) b32 b75 (neg2 b49) b33 b6 (neg2 b5) b63 (neg2 b7)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b30 : v 30 := u4x0 (d2979 v h) b71 b61 b33
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b59 : v 59 := u12x0 (d3293 v h) (neg2 b30) (neg2 b92) (neg2 b47) b61 (neg2 b89) b32 (neg2 b49) b66 (neg2 b5) b63 (neg2 b7)
  have b14 : v 14 := u4x3 h.g3.c702 b6 b63 (neg2 b59)
  have b12 : ¬ v 12 := u4x0 h.g1.c252 (neg2 b14) (neg2 b48) (neg2 b49)
  have b69 : ¬ v 69 := u11x0 (d3294 v h) (neg2 b14) (neg2 b30) (neg2 b92) (neg2 b47) b61 (neg2 b89) (neg2 b49) (neg2 b5) b63 (neg2 b7)
  have b35 : v 35 := u5x1 (d3041 v h) b32 b69 b66 (neg2 b92)
  have b78 : v 78 := u12x0 (d3296 v h) (neg2 b35) (neg2 b30) (neg2 b92) (neg2 b47) b61 (neg2 b89) (neg2 b49) b66 (neg2 b5) b63 (neg2 b7)
  have b50 : v 50 := u2x1 (d1878 v h) (neg2 b78)
  have b51 : v 51 := u2x1 (d1884 v h) (neg2 b78)
  have b72 : ¬ v 72 := u2x1 (d1616 v h) (neg2 b78)
  have b40 : v 40 := u11x4 (d2399 v h) b32 b61 (neg2 b89) (neg2 b5) (neg2 b49) (neg2 b47) (neg2 b7) (neg2 b78) b66 (neg2 b92)
  have b52 : ¬ v 52 := u3x1 (d1796 v h) (neg2 b5) (neg2 b51)
  have b39 : v 39 := u12x1 (d3295 v h) b72 (neg2 b35) (neg2 b30) (neg2 b92) (neg2 b47) b61 (neg2 b89) (neg2 b49) b66 (neg2 b5) (neg2 b7)
  have b19 : v 19 := u6x1 (d1899 v h) b12 b15 b6 b52 (neg2 b50)
  exact u4x4 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39) (neg2 b40)

theorem d3310 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 32 ∨ ¬ v 8 ∨ ¬ v 49 ∨ v 33 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b43 : ¬ v 43 := u4x0 (d3267 v h) (neg2 b49) b6 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b92 : ¬ v 92 := u12x0 (d3309 v h) (neg2 b89) b32 (neg2 b8) (neg2 b49) b33 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b46 : ¬ v 46 := u7x0 (d3176 v h) (neg2 b65) (neg2 b49) (neg2 b5) (neg2 b7) (neg2 b91) (neg2 b8)
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b45 : v 45 := u3x2 h.g7.c1418 (neg2 b89) (neg2 b77)
  have b34 : ¬ v 34 := u12x0 (d3273 v h) (neg2 b45) (neg2 b91) (neg2 b89) (neg2 b65) b61 (neg2 b49) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b71 : ¬ v 71 := u6x0 (d3286 v h) (neg2 b45) (neg2 b89) b32 b66 (neg2 b48)
  have b30 : v 30 := u4x0 h.g5.c964 b33 b34 b61
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b64 : v 64 := u6x0 (d1709 v h) (neg2 b91) b32 b63 (neg2 b69) (neg2 b29)
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b19 : v 19 := u5x1 (d2216 v h) (neg2 b65) (neg2 b64) (neg2 b30) (neg2 b29)
  have b18 : v 18 := u4x0 h.g4.c809 b66 (neg2 b64) (neg2 b65)
  have b39 : v 39 := u7x0 (d2463 v h) (neg2 b45) (neg2 b48) b72 b66 (neg2 b89) (neg2 b91)
  exact u7x7 (d3235 v h) (neg2 b39) (neg2 b19) (neg2 b18) (neg2 b89) b61 (neg2 b5) (neg2 b7)

theorem d3311 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 71 ∨ ¬ v 92 ∨ ¬ v 88 ∨ v 75 ∨ ¬ v 49 ∨ v 33 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b65 : ¬ v 65 := u11x0 (d3301 v h) b72 b61 (neg2 b92) b59 (neg2 b88) b75 (neg2 b49) b66 (neg2 b5) (neg2 b7)
  have b34 : v 34 := u4x2 h.g5.c973 b31 b63 b65
  have b12 : v 12 := u3x0 (d1861 v h) b65 b6
  exact u3x3 (d1817 v h) (neg2 b34) (neg2 b12) (neg2 b29)

theorem d3312 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 32 ∨ ¬ v 8 ∨ ¬ v 49 ∨ v 33 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u11x0 (d3310 v h) b32 (neg2 b8) (neg2 b49) b33 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b43 : ¬ v 43 := u4x0 (d3267 v h) (neg2 b49) b6 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b61 : v 61 := u12x0 (d3311 v h) b71 (neg2 b92) (neg2 b88) b75 (neg2 b49) b33 b66 b6 (neg2 b5) b63 (neg2 b7)
  have b12 : v 12 := u5x3 (d2308 v h) (neg2 b61) (neg2 b5) (neg2 b7) (neg2 b92)
  have b46 : ¬ v 46 := u4x2 h.g1.c248 (neg2 b8) (neg2 b12) (neg2 b48)
  have b35 : v 35 := u5x0 (d3082 v h) b32 (neg2 b12) b66 (neg2 b92)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b45 : v 45 := u3x2 h.g7.c1410 (neg2 b88) (neg2 b76)
  have b31 : ¬ v 31 := u4x0 h.g2.c498 (neg2 b35) (neg2 b45) (neg2 b49)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b30 : v 30 := u4x0 (d2290 v h) b33 b70 b59
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b52 : v 52 := u8x0 (d2286 v h) b78 (neg2 b92) b63 b6 (neg2 b8) (neg2 b7) (neg2 b88)
  have b53 : v 53 := u7x0 (d2417 v h) b78 b66 (neg2 b88) (neg2 b49) (neg2 b45) (neg2 b92)
  exact u4x4 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b52) (neg2 b53)

theorem d3313 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 30 ∨ ¬ v 91 ∨ v 32 ∨ ¬ v 49 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b34 : v 34 := u9x1 (d3253 v h) b32 (neg2 b44) (neg2 b49) (neg2 b91) b66 (neg2 b5) b63 (neg2 b7)
  exact u4x4 h.g2.c493 (neg2 b30) (neg2 b34) (neg2 b44) (neg2 b48)

theorem d3314 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 49 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b8 : v 8 := u8x0 (d3308 v h) (neg2 b49) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b43 : ¬ v 43 := u4x0 (d3267 v h) (neg2 b49) b6 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b33 : ¬ v 33 := u7x0 (d3290 v h) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u11x0 (d3310 v h) b32 (neg2 b8) (neg2 b49) b33 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b92 : ¬ v 92 := u11x0 (d3312 v h) b32 (neg2 b8) (neg2 b49) b33 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b73 : ¬ v 73 := u5x0 (d2227 v h) (neg2 b88) (neg2 b5) (neg2 b7) (neg2 b91)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b30 : v 30 := u4x0 (d2290 v h) b33 b70 b59
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b44 : ¬ v 44 := u10x0 (d3313 v h) (neg2 b30) (neg2 b91) b32 (neg2 b49) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b47 : v 47 := u8x1 (d2296 v h) b44 (neg2 b91) b75 (neg2 b5) (neg2 b7) b6 b59
  have b61 : v 61 := u13x0 (d3305 v h) (neg2 b30) b70 (neg2 b91) (neg2 b47) b59 (neg2 b88) b75 b66 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b12 : v 12 := u3x1 (d1862 v h) (neg2 b61) b6
  have b69 : ¬ v 69 := u12x0 (d3306 v h) (neg2 b12) (neg2 b91) (neg2 b47) (neg2 b88) b32 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b34 : v 34 := u4x2 h.g5.c974 b31 b63 (neg2 b71)
  have b74 : ¬ v 74 := u10x0 (d3304 v h) (neg2 b34) (neg2 b30) (neg2 b47) b59 b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b72 : v 72 := u3x0 h.g8.c1446 b73 b74
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b37 : v 37 := u2x1 (d1882 v h) (neg2 b72)
  have b78 : ¬ v 78 := u2x0 (d1616 v h) (neg2 b72)
  have b41 : ¬ v 41 := u3x0 (d1823 v h) (neg2 b12) (neg2 b36)
  have b38 : ¬ v 38 := u3x1 (d1784 v h) (neg2 b37) (neg2 b5)
  have b54 : v 54 := u9x0 (d2302 v h) b78 (neg2 b88) (neg2 b60) (neg2 b34) (neg2 b91) b63 (neg2 b30) b59
  have b65 : v 65 := u4x3 h.g5.c1090 b38 (neg2 b72) b41
  have b55 : ¬ v 55 := u4x3 h.g3.c586 (neg2 b47) (neg2 b48) (neg2 b54)
  have b56 : ¬ v 56 := u4x3 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b54)
  have b19 : v 19 := u6x0 (d2106 v h) b15 b59 (neg2 b91) (neg2 b18) (neg2 b65)
  exact u7x7 (d1905 v h) b66 (neg2 b19) (neg2 b64) b56 (neg2 b65) b55 (neg2 b54)

theorem d3315 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 33 ∨ v 6 ∨ ¬ v 5 ∨ v 87 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b61 : v 61 := u6x1 (d3141 v h) (neg2 b32) b6 (neg2 b7) (neg2 b5) b33
  have b89 : ¬ v 89 := u3x0 h.g7.c1414 (neg2 b61) b6
  have b59 : ¬ v 59 := u3x1 (d1859 v h) (neg2 b61) b6
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  exact u6x6 (d3224 v h) (neg2 b32) b33 b59 (neg2 b88) (neg2 b5) (neg2 b7)

theorem d3316 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 89 ∨ ¬ v 30 ∨ v 61 ∨ ¬ v 92 ∨ v 49 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b80 : ¬ v 80 := u5x0 (d2157 v h) (neg2 b7) (neg2 b92) (neg2 b5) (neg2 b89)
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b45 : ¬ v 45 := u6x1 (d2679 v h) (neg2 b68) b49 (neg2 b89) b59 (neg2 b5)
  have b39 : ¬ v 39 := u6x0 (d3097 v h) b59 (neg2 b18) (neg2 b65) (neg2 b7) b61
  have b26 : v 26 := u4x1 h.g4.c878 b23 b59 (neg2 b68)
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b52 : ¬ v 52 := u6x0 (d2292 v h) (neg2 b26) b61 (neg2 b24) (neg2 b5) b59
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b56 : v 56 := u5x1 (d2004 v h) b52 (neg2 b89) b63 b78
  have b42 : v 42 := u6x1 (d3234 v h) b39 (neg2 b44) (neg2 b92) b66 (neg2 b48)
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b51 : ¬ v 51 := u6x3 (d2237 v h) (neg2 b30) b63 (neg2 b56) (neg2 b48) (neg2 b44)
  have b40 : v 40 := u10x0 (d2398 v h) (neg2 b89) (neg2 b30) (neg2 b35) (neg2 b5) b66 b72 (neg2 b92) (neg2 b7) b61
  have b54 : v 54 := u4x1 h.g7.c1285 b51 (neg2 b79) b61
  exact u8x8 (d3148 v h) (neg2 b54) (neg2 b40) (neg2 b42) b78 (neg2 b26) (neg2 b24) (neg2 b89) b63

theorem d3317 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 14 ∨ ¬ v 89 ∨ v 61 ∨ ¬ v 92 ∨ v 49 ∨ v 32 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b75 : ¬ v 75 := u2x1 (d2864 v h) (neg2 b69)
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  have b67 : v 67 := u4x2 h.g5.c996 b32 b66 b35
  have b26 : ¬ v 26 := u7x1 (d2635 v h) (neg2 b45) (neg2 b24) (neg2 b92) b61 (neg2 b7) (neg2 b5)
  exact u4x4 h.g4.c881 b23 b26 (neg2 b67) (neg2 b68)

theorem d3318 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 24 ∨ v 61 ∨ ¬ v 92 ∨ v 49 ∨ v 66 ∨ ¬ v 5 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b46 : ¬ v 46 := u4x3 h.g0.c117 (neg2 b5) (neg2 b7) (neg2 b45)
  have b26 : ¬ v 26 := u7x1 (d2635 v h) (neg2 b45) (neg2 b24) (neg2 b92) b61 (neg2 b7) (neg2 b5)
  have b67 : v 67 := u4x2 h.g6.c1212 b46 b66 b49
  exact u4x4 h.g4.c881 b23 b26 (neg2 b67) (neg2 b68)

theorem d3319 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 30 ∨ ¬ v 92 ∨ v 8 ∨ v 49 ∨ v 32 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b80 : ¬ v 80 := u5x0 (d2157 v h) (neg2 b7) (neg2 b92) (neg2 b5) (neg2 b89)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b59 : v 59 := u11x0 (d3316 v h) (neg2 b89) (neg2 b30) b61 (neg2 b92) b49 b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b69 : ¬ v 69 := u11x0 (d3317 v h) (neg2 b14) (neg2 b89) b61 (neg2 b92) b49 b32 b66 (neg2 b5) b63 (neg2 b7)
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b45 : ¬ v 45 := u8x0 (d3318 v h) (neg2 b24) b61 (neg2 b92) b49 b66 (neg2 b5) (neg2 b7)
  have b64 : v 64 := u4x2 h.g6.c1185 b45 b63 b49
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b19 : v 19 := u4x1 h.g4.c799 b16 (neg2 b64) b61
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b39 : ¬ v 39 := u7x0 (d3235 v h) (neg2 b19) (neg2 b18) (neg2 b89) b61 (neg2 b5) (neg2 b7)
  have b46 : ¬ v 46 := u3x2 (d1791 v h) (neg2 b44) (neg2 b7)
  have b42 : v 42 := u6x1 (d3234 v h) b39 (neg2 b44) (neg2 b92) b66 (neg2 b48)
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b40 : v 40 := u10x0 (d2398 v h) (neg2 b89) (neg2 b30) (neg2 b35) (neg2 b5) b66 b72 (neg2 b92) (neg2 b7) b61
  have b67 : v 67 := u4x2 h.g6.c1212 b46 b66 b49
  have b26 : v 26 := u4x1 h.g4.c881 b23 (neg2 b67) (neg2 b68)
  have b54 : ¬ v 54 := u8x0 (d3148 v h) (neg2 b40) (neg2 b42) b78 (neg2 b26) (neg2 b24) (neg2 b89) b63
  have b51 : v 51 := u4x0 h.g7.c1285 b54 (neg2 b79) b61
  have b52 : ¬ v 52 := u3x1 (d1796 v h) (neg2 b5) (neg2 b51)
  have b56 : ¬ v 56 := u4x3 h.g2.c515 (neg2 b30) (neg2 b35) (neg2 b51)
  exact u5x5 (d2004 v h) b52 b56 (neg2 b89) b63 b78

theorem d3320 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 75 ∨ ¬ v 92 ∨ v 49 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b76 : ¬ v 76 := u4x2 h.g6.c1215 b46 b66 b49
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d3321 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 8 ∨ v 49 ∨ v 33 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b32 : ¬ v 32 := u6x0 (d3315 v h) b33 b6 (neg2 b5) b87 (neg2 b7)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b30 : v 30 := u4x0 (d2979 v h) b71 b61 b33
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b89 : ¬ v 89 := u11x0 (d3319 v h) (neg2 b30) (neg2 b92) b8 b49 b32 b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b75 : ¬ v 75 := u2x1 (d2864 v h) (neg2 b69)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b65 : ¬ v 65 := u6x3 (d2307 v h) (neg2 b46) (neg2 b5) (neg2 b7) (neg2 b92) b59
  exact u9x9 (d2171 v h) b63 (neg2 b92) (neg2 b88) b65 b8 (neg2 b5) (neg2 b46) (neg2 b29) (neg2 b7)

theorem d3322 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 30 ∨ ¬ v 91 ∨ v 49 ∨ v 32 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b75 : ¬ v 75 := u2x1 (d2864 v h) (neg2 b69)
  have b64 : v 64 := u6x0 (d1709 v h) (neg2 b91) b32 b63 (neg2 b69) (neg2 b29)
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b19 : v 19 := u5x1 (d2216 v h) (neg2 b65) (neg2 b64) (neg2 b30) (neg2 b29)
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b39 : v 39 := u7x0 (d2463 v h) (neg2 b45) (neg2 b48) b72 b66 (neg2 b89) (neg2 b91)
  exact u7x7 (d3235 v h) (neg2 b39) (neg2 b19) (neg2 b18) (neg2 b89) b61 (neg2 b5) (neg2 b7)

theorem d3323 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 61 ∨ ¬ v 88 ∨ ¬ v 91 ∨ v 8 ∨ v 49 ∨ v 33 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b26 : v 26 := u4x1 h.g4.c877 b23 b59 b61
  have b52 : ¬ v 52 := u6x0 (d2292 v h) (neg2 b26) b61 (neg2 b24) (neg2 b5) b59
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b32 : ¬ v 32 := u6x0 (d3315 v h) b33 b6 (neg2 b5) b87 (neg2 b7)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b30 : v 30 := u4x0 (d2290 v h) b33 b70 b59
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b46 : ¬ v 46 := u3x2 (d1791 v h) (neg2 b44) (neg2 b7)
  have b34 : ¬ v 34 := u4x1 h.g2.c493 (neg2 b30) (neg2 b44) (neg2 b48)
  have b71 : ¬ v 71 := u4x3 h.g5.c992 b31 b33 b34
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b12 : v 12 := u8x1 (d2223 v h) b8 b46 (neg2 b30) (neg2 b29) b47 (neg2 b91) b63
  have b54 : v 54 := u8x1 (d2230 v h) b52 (neg2 b88) (neg2 b44) b59 (neg2 b48) b78 b63
  exact u12x12 (d2298 v h) (neg2 b69) (neg2 b30) (neg2 b26) (neg2 b54) (neg2 b24) (neg2 b12) b63 (neg2 b5) (neg2 b7) b6 b59 (neg2 b88)

theorem d3324 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 8 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b33 : ¬ v 33 := u7x0 (d3290 v h) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b32 : ¬ v 32 := u6x0 (d3315 v h) b33 b6 (neg2 b5) b87 (neg2 b7)
  have b49 : ¬ v 49 := u8x1 (d3314 v h) b32 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b92 : ¬ v 92 := u10x0 (d3321 v h) b8 b49 b33 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b30 : v 30 := u4x0 (d2290 v h) b33 b70 b59
  have b89 : ¬ v 89 := u11x0 (d3322 v h) (neg2 b30) (neg2 b91) b49 b32 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b47 : v 47 := u12x0 (d3323 v h) b61 (neg2 b88) (neg2 b91) b8 b49 b33 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b75 : v 75 := u13x7 (d3305 v h) b61 (neg2 b30) b70 (neg2 b91) (neg2 b47) b59 (neg2 b88) b66 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b34 : v 34 := u12x2 (d3264 v h) b32 b49 (neg2 b47) (neg2 b91) b8 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  exact u4x4 h.g2.c493 (neg2 b30) (neg2 b34) (neg2 b44) (neg2 b48)

theorem d3325 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 8 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b61 : v 61 := u8x0 (d3324 v h) b8 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b33 : ¬ v 33 := u7x0 (d3290 v h) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b32 : ¬ v 32 := u6x0 (d3315 v h) b33 b6 (neg2 b5) b87 (neg2 b7)
  have b49 : ¬ v 49 := u8x1 (d3314 v h) b32 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b92 : ¬ v 92 := u10x0 (d3321 v h) b8 b49 b33 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b30 : v 30 := u4x0 (d2290 v h) b33 b70 b59
  have b89 : ¬ v 89 := u11x0 (d3322 v h) (neg2 b30) (neg2 b91) b49 b32 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b47 : ¬ v 47 := u12x3 (d3306 v h) (neg2 b69) (neg2 b12) (neg2 b91) (neg2 b88) b32 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b68 : v 68 := u4x3 h.g5.c1000 b32 b66 b34
  have b26 : v 26 := u4x1 h.g4.c878 b23 b59 (neg2 b68)
  have b54 : ¬ v 54 := u12x3 (d2298 v h) (neg2 b69) (neg2 b30) (neg2 b26) (neg2 b24) (neg2 b12) b63 (neg2 b5) (neg2 b7) b6 b59 (neg2 b88)
  have b52 : ¬ v 52 := u7x2 (d2232 v h) (neg2 b60) b78 b54 (neg2 b88) b59 (neg2 b91)
  exact u8x8 (d2230 v h) b52 b54 (neg2 b88) (neg2 b44) b59 (neg2 b48) b78 b63

theorem d3326 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b33 : ¬ v 33 := u7x0 (d3290 v h) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b32 : ¬ v 32 := u6x0 (d3315 v h) b33 b6 (neg2 b5) b87 (neg2 b7)
  have b49 : ¬ v 49 := u8x1 (d3314 v h) b32 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b92 : ¬ v 92 := u10x0 (d3321 v h) b8 b49 b33 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b30 : v 30 := u4x0 (d2290 v h) b33 b70 b59
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b89 : ¬ v 89 := u11x0 (d3322 v h) (neg2 b30) (neg2 b91) b49 b32 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b73 : ¬ v 73 := u5x0 (d2227 v h) (neg2 b88) (neg2 b5) (neg2 b7) (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b61 : v 61 := u8x0 (d3324 v h) b8 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b69 : ¬ v 69 := u8x0 (d3325 v h) b8 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b34 : v 34 := u4x2 h.g5.c974 b31 b63 (neg2 b71)
  have b44 : ¬ v 44 := u4x2 h.g2.c493 (neg2 b30) (neg2 b34) (neg2 b48)
  have b47 : v 47 := u4x1 h.g6.c1176 b44 b59 b49
  have b74 : ¬ v 74 := u10x0 (d3304 v h) (neg2 b34) (neg2 b30) (neg2 b47) b59 b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b72 : v 72 := u3x0 h.g8.c1446 b73 b74
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b37 : v 37 := u2x1 (d1882 v h) (neg2 b72)
  have b78 : ¬ v 78 := u2x0 (d1616 v h) (neg2 b72)
  have b41 : ¬ v 41 := u3x0 (d1823 v h) (neg2 b12) (neg2 b36)
  have b39 : ¬ v 39 := u3x1 (d1785 v h) (neg2 b37) (neg2 b7)
  have b54 : v 54 := u9x0 (d2302 v h) b78 (neg2 b88) (neg2 b60) (neg2 b34) (neg2 b91) b63 (neg2 b30) b59
  have b68 : v 68 := u4x3 h.g6.c1108 b39 b66 b41
  have b55 : ¬ v 55 := u4x3 h.g3.c586 (neg2 b47) (neg2 b48) (neg2 b54)
  have b26 : v 26 := u4x1 h.g4.c878 b23 b59 (neg2 b68)
  have b52 : v 52 := u5x0 (d1990 v h) (neg2 b88) b55 b63 b78
  exact u4x4 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b52) (neg2 b54)

theorem d3327 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 30 ∨ ¬ v 65 ∨ v 61 ∨ v 71 ∨ ¬ v 92 ∨ v 49 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u11x1 (d3316 v h) b59 (neg2 b30) b61 (neg2 b92) b49 b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b46 : ¬ v 46 := u6x0 (d2307 v h) (neg2 b5) (neg2 b7) (neg2 b65) (neg2 b92) b59
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b75 : v 75 := u5x1 (d3320 v h) b46 (neg2 b92) b49 b66
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d3328 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 8 ∨ v 49 ∨ v 33 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b32 : ¬ v 32 := u6x0 (d3315 v h) b33 b6 (neg2 b5) b87 (neg2 b7)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b12 : ¬ v 12 := u6x0 (d2452 v h) b49 (neg2 b48) (neg2 b92) b66 (neg2 b8)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  have b14 : v 14 := u3x0 (d1863 v h) b12 b6
  have b65 : v 65 := u3x1 (d1861 v h) b12 b6
  have b30 : v 30 := u4x0 (d2979 v h) b71 b61 b33
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b59 : v 59 := u12x0 (d3327 v h) (neg2 b30) (neg2 b65) b61 b71 (neg2 b92) b49 b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : ¬ v 88 := u3x0 h.g7.c1406 (neg2 b59) b6
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b80 : ¬ v 80 := u5x0 (d2157 v h) (neg2 b7) (neg2 b92) (neg2 b5) (neg2 b89)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b69 : ¬ v 69 := u11x0 (d3317 v h) (neg2 b14) (neg2 b89) b61 (neg2 b92) b49 b32 b66 (neg2 b5) b63 (neg2 b7)
  have b45 : ¬ v 45 := u8x0 (d3318 v h) (neg2 b24) b61 (neg2 b92) b49 b66 (neg2 b5) (neg2 b7)
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b64 : v 64 := u4x2 h.g6.c1185 b45 b63 b49
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b19 : v 19 := u4x1 h.g4.c773 b15 (neg2 b64) (neg2 b65)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b39 : ¬ v 39 := u7x0 (d3235 v h) (neg2 b19) (neg2 b18) (neg2 b89) b61 (neg2 b5) (neg2 b7)
  have b42 : v 42 := u6x1 (d3234 v h) b39 (neg2 b44) (neg2 b92) b66 (neg2 b48)
  have b53 : ¬ v 53 := u7x5 (d1483 v h) (neg2 b5) (neg2 b8) (neg2 b59) (neg2 b7) b78 (neg2 b92)
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b40 : v 40 := u10x0 (d2398 v h) (neg2 b89) (neg2 b30) (neg2 b35) (neg2 b5) b66 b72 (neg2 b92) (neg2 b7) b61
  have b56 : v 56 := u5x1 (d2415 v h) b53 b78 b66 (neg2 b92)
  have b51 : ¬ v 51 := u6x3 (d2237 v h) (neg2 b30) b63 (neg2 b56) (neg2 b48) (neg2 b44)
  have b54 : ¬ v 54 := u4x2 h.g3.c566 (neg2 b40) (neg2 b42) (neg2 b56)
  exact u4x4 h.g7.c1285 b51 b54 (neg2 b79) b61

theorem d3329 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 61 ∨ ¬ v 88 ∨ ¬ v 30 ∨ v 59 ∨ v 70 ∨ ¬ v 91 ∨ ¬ v 8 ∨ v 49 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b26 : v 26 := u4x1 h.g4.c877 b23 b59 b61
  have b52 : ¬ v 52 := u6x0 (d2292 v h) (neg2 b26) b61 (neg2 b24) (neg2 b5) b59
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b19 : v 19 := u4x1 h.g4.c796 b16 b59 b61
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b75 : ¬ v 75 := u2x1 (d2864 v h) (neg2 b69)
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b47 : ¬ v 47 := u13x4 (d3305 v h) b61 (neg2 b30) b70 (neg2 b91) b59 (neg2 b88) b75 b66 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b46 : ¬ v 46 := u3x2 (d1791 v h) (neg2 b44) (neg2 b7)
  have b12 : ¬ v 12 := u16x8 (d2294 v h) (neg2 b44) (neg2 b26) (neg2 b24) b47 (neg2 b91) (neg2 b8) (neg2 b19) (neg2 b18) (neg2 b5) (neg2 b7) b63 b72 b75 (neg2 b29) (neg2 b88)
  have b54 : v 54 := u8x1 (d2230 v h) b52 (neg2 b88) (neg2 b44) b59 (neg2 b48) b78 b63
  exact u11x11 (d2225 v h) b12 b46 (neg2 b19) (neg2 b30) (neg2 b29) b52 (neg2 b88) (neg2 b54) b47 (neg2 b91) b63

theorem d3330 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 88 ∨ ¬ v 30 ∨ v 59 ∨ v 70 ∨ ¬ v 91 ∨ ¬ v 8 ∨ v 49 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b69 : ¬ v 69 := u14x0 (d3329 v h) b61 (neg2 b88) (neg2 b30) b59 b70 (neg2 b91) (neg2 b8) b49 b66 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b34 : v 34 := u4x2 h.g5.c974 b31 b63 (neg2 b71)
  have b44 : ¬ v 44 := u4x2 h.g2.c493 (neg2 b30) (neg2 b34) (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b47 : v 47 := u4x1 h.g6.c1176 b44 b59 b49
  exact u13x13 (d3305 v h) b61 (neg2 b30) b70 (neg2 b91) (neg2 b47) b59 (neg2 b88) b75 b66 (neg2 b5) b63 (neg2 b7) (neg2 b60)

theorem d3331 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 59 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b33 : ¬ v 33 := u7x0 (d3290 v h) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b32 : ¬ v 32 := u6x0 (d3315 v h) b33 b6 (neg2 b5) b87 (neg2 b7)
  have b49 : ¬ v 49 := u8x1 (d3314 v h) b32 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b8 : v 8 := u7x0 (d3326 v h) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b92 : ¬ v 92 := u10x0 (d3328 v h) (neg2 b8) b49 b33 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b30 : v 30 := u4x0 (d2290 v h) b33 b70 b59
  have b89 : ¬ v 89 := u11x0 (d3322 v h) (neg2 b30) (neg2 b91) b49 b32 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b61 : v 61 := u13x0 (d3330 v h) (neg2 b88) (neg2 b30) b59 b70 (neg2 b91) (neg2 b8) b49 b66 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b12 : v 12 := u3x1 (d1862 v h) (neg2 b61) b6
  have b43 : ¬ v 43 := u3x1 (d1829 v h) (neg2 b48) (neg2 b12)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b47 : ¬ v 47 := u12x3 (d3306 v h) (neg2 b69) (neg2 b12) (neg2 b91) (neg2 b88) b32 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b68 : v 68 := u4x3 h.g5.c1000 b32 b66 b34
  have b65 : v 65 := u4x3 h.g5.c991 b31 b33 b34
  have b26 : v 26 := u4x1 h.g4.c878 b23 b59 (neg2 b68)
  have b19 : v 19 := u6x0 (d2106 v h) b15 b59 (neg2 b91) (neg2 b18) (neg2 b65)
  exact u16x16 (d2294 v h) (neg2 b44) (neg2 b26) (neg2 b24) b47 (neg2 b91) (neg2 b8) (neg2 b19) (neg2 b18) (neg2 b12) (neg2 b5) (neg2 b7) b63 b72 b75 (neg2 b29) (neg2 b88)

theorem d3332 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b33 : ¬ v 33 := u7x0 (d3290 v h) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b32 : ¬ v 32 := u6x0 (d3315 v h) b33 b6 (neg2 b5) b87 (neg2 b7)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b49 : ¬ v 49 := u8x1 (d3314 v h) b32 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b8 : v 8 := u7x0 (d3326 v h) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b92 : ¬ v 92 := u10x0 (d3328 v h) (neg2 b8) b49 b33 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b30 : v 30 := u4x0 (d2290 v h) b33 b70 b59
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b89 : ¬ v 89 := u11x0 (d3322 v h) (neg2 b30) (neg2 b91) b49 b32 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b73 : ¬ v 73 := u5x0 (d2227 v h) (neg2 b88) (neg2 b5) (neg2 b7) (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b61 : v 61 := u13x0 (d3330 v h) (neg2 b88) (neg2 b30) b59 b70 (neg2 b91) (neg2 b8) b49 b66 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b12 : v 12 := u3x1 (d1862 v h) (neg2 b61) b6
  have b69 : ¬ v 69 := u8x0 (d3331 v h) b59 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b34 : v 34 := u4x2 h.g5.c974 b31 b63 (neg2 b71)
  have b44 : ¬ v 44 := u4x2 h.g2.c493 (neg2 b30) (neg2 b34) (neg2 b48)
  have b47 : v 47 := u4x1 h.g6.c1176 b44 b59 b49
  have b74 : ¬ v 74 := u10x0 (d3304 v h) (neg2 b34) (neg2 b30) (neg2 b47) b59 b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b72 : v 72 := u3x0 h.g8.c1446 b73 b74
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b78 : ¬ v 78 := u2x0 (d1616 v h) (neg2 b72)
  have b39 : ¬ v 39 := u3x1 (d1821 v h) (neg2 b36) (neg2 b8)
  have b54 : v 54 := u9x0 (d2302 v h) b78 (neg2 b88) (neg2 b60) (neg2 b34) (neg2 b91) b63 (neg2 b30) b59
  have b68 : v 68 := u5x3 (d2888 v h) b39 b74 (neg2 b12) (neg2 b91)
  have b55 : ¬ v 55 := u4x3 h.g3.c586 (neg2 b47) (neg2 b48) (neg2 b54)
  have b26 : v 26 := u4x1 h.g4.c878 b23 b59 (neg2 b68)
  have b52 : v 52 := u5x0 (d1990 v h) (neg2 b88) b55 b63 b78
  exact u4x4 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b52) (neg2 b54)

theorem d3333 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b33 : ¬ v 33 := u7x0 (d3290 v h) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b32 : ¬ v 32 := u6x0 (d3315 v h) b33 b6 (neg2 b5) b87 (neg2 b7)
  have b49 : ¬ v 49 := u8x1 (d3314 v h) b32 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b8 : v 8 := u7x0 (d3326 v h) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b92 : ¬ v 92 := u10x0 (d3328 v h) (neg2 b8) b49 b33 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : v 59 := u7x0 (d3332 v h) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b88 : ¬ v 88 := u3x0 h.g7.c1406 (neg2 b59) b6
  have b61 : ¬ v 61 := u3x0 (d1859 v h) (neg2 b59) b6
  have b65 : v 65 := u3x0 (d1858 v h) (neg2 b59) b6
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b30 : ¬ v 30 := u11x1 (d3322 v h) (neg2 b89) (neg2 b91) b49 b32 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b31 : v 31 := u5x0 (d3140 v h) b30 b6 b61 b33
  have b34 : v 34 := u4x2 h.g5.c964 b30 b33 b61
  have b45 : ¬ v 45 := u4x2 h.g2.c497 (neg2 b31) (neg2 b34) (neg2 b48)
  have b64 : v 64 := u4x2 h.g6.c1185 b45 b63 b49
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b39 : ¬ v 39 := u7x0 (d3235 v h) (neg2 b19) (neg2 b18) (neg2 b89) b61 (neg2 b5) (neg2 b7)
  have b73 : ¬ v 73 := u3x1 h.g8.c1434 (neg2 b91) b39
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b38 : v 38 := u3x2 h.g7.c1417 (neg2 b89) (neg2 b74)
  have b41 : v 41 := u6x0 (d2660 v h) (neg2 b74) b63 (neg2 b7) (neg2 b5) b66
  exact u4x4 h.g2.c476 (neg2 b31) (neg2 b34) (neg2 b38) (neg2 b41)

theorem d3334 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 91 ∨ ¬ v 33 ∨ v 75 ∨ ¬ v 49 ∨ ¬ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b89 : ¬ v 89 := u3x0 h.g7.c1415 (neg2 b68) b24
  have b27 : v 27 := u4x2 h.g4.c893 b24 b63 (neg2 b68)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b47 : v 47 := u9x1 (d3299 v h) (neg2 b92) b89 b8 b75 b6 (neg2 b5) b87 (neg2 b7)
  have b12 : ¬ v 12 := u3x2 (d1811 v h) (neg2 b27) (neg2 b22)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b45 : ¬ v 45 := u10x2 (d3196 v h) (neg2 b49) (neg2 b47) b6 (neg2 b5) b89 (neg2 b66) (neg2 b33) (neg2 b7) b63
  have b65 : v 65 := u3x1 (d1861 v h) b12 b6
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b46 : ¬ v 46 := u6x0 (d2307 v h) (neg2 b5) (neg2 b7) (neg2 b65) (neg2 b92) b59
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  exact u3x3 h.g8.c1443 (neg2 b92) (neg2 b77) b46

theorem d3335 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 59 ∨ ¬ v 8 ∨ ¬ v 33 ∨ ¬ v 49 ∨ ¬ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b47 : v 47 := u6x0 (d2014 v h) b59 b61 (neg2 b89) b24 (neg2 b66)
  have b54 : v 54 := u8x0 (d3184 v h) (neg2 b5) (neg2 b7) b6 (neg2 b89) (neg2 b66) b63 (neg2 b8)
  exact u8x8 (d3185 v h) (neg2 b49) (neg2 b54) (neg2 b47) (neg2 b89) b69 b78 (neg2 b33) b63

theorem d3338 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 49 ∨ v 24 ∨ ¬ v 23 ∨ v 63 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b27 : ¬ v 27 := u4x1 h.g2.c430 (neg2 b23) (neg2 b44) (neg2 b48)
  have b28 : ¬ v 28 := u4x1 h.g2.c431 (neg2 b23) (neg2 b44) (neg2 b49)
  exact u4x4 h.g4.c894 b24 b63 b27 b28

theorem d3339 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 89 ∨ v 59 ∨ ¬ v 33 ∨ ¬ v 49 ∨ ¬ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b67 : ¬ v 67 := u3x1 h.g7.c1407 (neg2 b88) b24
  have b44 : ¬ v 44 := u6x0 (d3338 v h) (neg2 b49) b24 (neg2 b23) b63 (neg2 b48)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b54 : v 54 := u8x1 (d3195 v h) b61 b67 b59 (neg2 b5) b89 (neg2 b66) (neg2 b7)
  have b47 : v 47 := u4x1 h.g6.c1174 b44 b59 b61
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g3.c586 (neg2 b47) (neg2 b48) (neg2 b54)
  have b31 : v 31 := u4x0 h.g5.c975 b63 b34 b35
  have b52 : v 52 := u5x0 (d1990 v h) (neg2 b88) b55 b63 b78
  exact u4x4 h.g2.c517 (neg2 b31) (neg2 b33) (neg2 b52) (neg2 b54)

theorem d3340 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 8 ∨ ¬ v 33 ∨ ¬ v 49 ∨ ¬ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u10x0 (d3335 v h) b59 (neg2 b8) (neg2 b33) (neg2 b49) (neg2 b66) b6 (neg2 b5) b63 (neg2 b7)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b67 : ¬ v 67 := u3x1 h.g7.c1407 (neg2 b88) b24
  have b61 : v 61 := u10x0 (d3339 v h) b89 b59 (neg2 b33) (neg2 b49) (neg2 b66) (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b12 : v 12 := u3x1 (d1862 v h) (neg2 b61) b6
  have b46 : ¬ v 46 := u4x2 h.g1.c248 (neg2 b8) (neg2 b12) (neg2 b48)
  have b27 : ¬ v 27 := u3x0 (d1811 v h) (neg2 b22) (neg2 b12)
  have b28 : v 28 := u4x3 h.g4.c894 b24 b63 b27
  have b68 : ¬ v 68 := u4x3 h.g5.c902 b24 (neg2 b66) b27
  have b47 : v 47 := u4x1 h.g6.c1228 b46 b67 b68
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b10 : ¬ v 10 := u4x0 h.g1.c250 (neg2 b12) (neg2 b47) (neg2 b48)
  have b26 : ¬ v 26 := u4x0 h.g2.c440 (neg2 b28) (neg2 b47) (neg2 b49)
  have b31 : v 31 := u4x0 h.g5.c975 b63 b34 b35
  have b54 : v 54 := u11x1 (d2020 v h) (neg2 b28) (neg2 b88) b26 b10 b24 b6 b63 (neg2 b23) (neg2 b22) b78
  have b52 : ¬ v 52 := u4x2 h.g2.c517 (neg2 b31) (neg2 b33) (neg2 b54)
  have b55 : ¬ v 55 := u4x3 h.g3.c586 (neg2 b47) (neg2 b48) (neg2 b54)
  exact u5x5 (d1990 v h) b52 (neg2 b88) b55 b63 b78

theorem d3341 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 33 ∨ ¬ v 49 ∨ ¬ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b59 : v 59 := u10x0 (d3340 v h) (neg2 b8) (neg2 b33) (neg2 b49) (neg2 b66) b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : ¬ v 88 := u3x0 h.g7.c1406 (neg2 b59) b6
  have b14 : v 14 := u4x3 h.g3.c702 b6 b63 (neg2 b59)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b54 : v 54 := u8x1 (d3183 v h) (neg2 b14) (neg2 b5) (neg2 b7) (neg2 b89) (neg2 b66) b63 (neg2 b8)
  have b46 : ¬ v 46 := u4x2 h.g1.c249 (neg2 b8) (neg2 b14) (neg2 b49)
  have b28 : ¬ v 28 := u3x0 (d1812 v h) (neg2 b14) (neg2 b22)
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b47 : ¬ v 47 := u8x2 (d3185 v h) (neg2 b49) (neg2 b54) (neg2 b89) b69 b78 (neg2 b33) b63
  have b67 : ¬ v 67 := u4x2 h.g5.c900 b24 (neg2 b66) b28
  exact u4x4 h.g6.c1228 b46 b47 b67 b68

theorem d3342 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 32 ∨ ¬ v 49 ∨ ¬ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b43 : ¬ v 43 := u4x0 (d3267 v h) (neg2 b49) b6 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b8 : ¬ v 8 := u9x0 (d3341 v h) (neg2 b33) (neg2 b49) (neg2 b66) b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u10x1 (d3334 v h) b8 (neg2 b33) b75 (neg2 b49) (neg2 b66) b6 (neg2 b5) b63 (neg2 b7)
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b65 : v 65 := u4x3 h.g5.c898 b24 (neg2 b66) (neg2 b67)
  have b68 : ¬ v 68 := u4x3 h.g5.c899 b24 (neg2 b66) (neg2 b67)
  have b88 : ¬ v 88 := u3x0 h.g7.c1407 (neg2 b67) b24
  have b28 : v 28 := u4x3 h.g4.c891 b24 b63 (neg2 b67)
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b12 : v 12 := u3x1 (d1870 v h) b68 b8
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b14 : ¬ v 14 := u3x1 (d1812 v h) (neg2 b28) (neg2 b22)
  have b31 : v 31 := u3x2 h.g7.c1416 (neg2 b89) (neg2 b71)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b64 : v 64 := u3x1 (d1857 v h) b14 b6
  have b74 : ¬ v 74 := u6x0 (d2887 v h) (neg2 b89) (neg2 b33) b59 (neg2 b31) (neg2 b5)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b39 : v 39 := u5x0 (d2888 v h) b74 (neg2 b12) b68 (neg2 b91)
  exact u6x6 (d3097 v h) (neg2 b39) b59 (neg2 b18) (neg2 b65) (neg2 b7) b61

theorem d3343 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 49 ∨ ¬ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b33 : ¬ v 33 := u9x0 (d3342 v h) b32 (neg2 b49) (neg2 b66) b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b89 : ¬ v 89 := u6x3 (d3201 v h) (neg2 b5) (neg2 b66) b6 b33 (neg2 b7)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b67 : ¬ v 67 := u3x1 h.g7.c1407 (neg2 b88) b24
  have b61 : v 61 := u8x0 (d3208 v h) b67 b69 b6 (neg2 b5) (neg2 b88) b33 (neg2 b7)
  have b68 : v 68 := u4x3 h.g5.c1012 b32 b33 b67
  have b12 : v 12 := u3x1 (d1862 v h) (neg2 b61) b6
  have b27 : v 27 := u4x2 h.g4.c893 b24 b63 (neg2 b68)
  exact u3x3 (d1811 v h) (neg2 b27) (neg2 b22) (neg2 b12)

theorem d3344 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b43 : ¬ v 43 := u4x0 (d3267 v h) (neg2 b49) b6 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b44 : ¬ v 44 := u6x0 (d3338 v h) (neg2 b49) b24 (neg2 b23) b63 (neg2 b48)
  have b32 : v 32 := u8x0 (d3343 v h) (neg2 b49) (neg2 b66) b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b31 : ¬ v 31 := u4x2 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b32)
  have b33 : v 33 := u6x1 (d3315 v h) (neg2 b32) b6 (neg2 b5) b87 (neg2 b7)
  have b8 : ¬ v 8 := u9x0 (d3341 v h) (neg2 b33) (neg2 b49) (neg2 b66) b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u10x1 (d3334 v h) b8 (neg2 b33) b75 (neg2 b49) (neg2 b66) b6 (neg2 b5) b63 (neg2 b7)
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b47 : v 47 := u8x1 (d2296 v h) b44 (neg2 b91) b75 (neg2 b5) (neg2 b7) b6 b59
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  exact u4x4 h.g5.c975 b31 b63 b34 b35

theorem d3345 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 8 ∨ v 59 ∨ ¬ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b49 : ¬ v 49 := u7x0 (d3344 v h) (neg2 b66) b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b67 : ¬ v 67 := u4x2 h.g4.c890 b24 b63 (neg2 b68)
  have b89 : ¬ v 89 := u3x0 h.g7.c1415 (neg2 b68) b24
  have b27 : v 27 := u4x2 h.g4.c893 b24 b63 (neg2 b68)
  have b54 : v 54 := u8x1 (d3195 v h) b61 b67 b59 (neg2 b5) b89 (neg2 b66) (neg2 b7)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b43 : ¬ v 43 := u4x2 h.g2.c425 (neg2 b22) (neg2 b27) (neg2 b48)
  have b44 : ¬ v 44 := u4x2 h.g2.c430 (neg2 b23) (neg2 b27) (neg2 b48)
  have b12 : ¬ v 12 := u3x2 (d1811 v h) (neg2 b27) (neg2 b22)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b47 : v 47 := u4x1 h.g6.c1176 b44 b59 b49
  have b65 : v 65 := u3x1 (d1861 v h) b12 b6
  have b55 : ¬ v 55 := u4x3 h.g3.c586 (neg2 b47) (neg2 b48) (neg2 b54)
  have b46 : ¬ v 46 := u6x0 (d2307 v h) (neg2 b5) (neg2 b7) (neg2 b65) (neg2 b92) b59
  have b52 : v 52 := u5x0 (d1990 v h) (neg2 b88) b55 b63 b78
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b45 : ¬ v 45 := u4x0 h.g3.c580 (neg2 b47) (neg2 b52) (neg2 b54)
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  exact u4x4 h.g6.c1188 b45 b63 (neg2 b76) b49

theorem d3346 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 59 ∨ ¬ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b49 : ¬ v 49 := u7x0 (d3344 v h) (neg2 b66) b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b92 : ¬ v 92 := u9x0 (d3345 v h) b8 b59 (neg2 b66) b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b68 : ¬ v 68 := u4x3 h.g5.c899 b24 (neg2 b66) (neg2 b67)
  have b88 : ¬ v 88 := u3x0 h.g7.c1407 (neg2 b67) b24
  have b12 : v 12 := u3x1 (d1870 v h) b68 b8
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b43 : ¬ v 43 := u3x1 (d1829 v h) (neg2 b48) (neg2 b12)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b47 : v 47 := u6x0 (d2014 v h) b59 b61 (neg2 b89) b24 (neg2 b66)
  have b45 : ¬ v 45 := u9x3 (d2926 v h) (neg2 b89) b69 b24 b63 (neg2 b47) (neg2 b7) (neg2 b5) b8
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  exact u5x5 (d2007 v h) b45 b75 b49 (neg2 b89) b63

theorem d3347 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ v 34 ∨ ¬ v 54 ∨ ¬ v 47 ∨ ¬ v 89 ∨ ¬ v 33 ∨ v 78 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : ¬ v 35 := u8x5 (d2008 v h) (neg2 b54) (neg2 b45) (neg2 b47) (neg2 b33) (neg2 b89) b63 b78
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  exact u4x4 h.g5.c975 b31 b63 b34 b35

theorem d3348 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 91 ∨ v 59 ∨ ¬ v 33 ∨ ¬ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b8 : v 8 := u8x0 (d3346 v h) b59 (neg2 b66) b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b49 : ¬ v 49 := u7x0 (d3344 v h) (neg2 b66) b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b47 : v 47 := u6x0 (d2014 v h) b59 b61 (neg2 b89) b24 (neg2 b66)
  have b54 : v 54 := u8x0 (d3184 v h) (neg2 b5) (neg2 b7) b6 (neg2 b89) (neg2 b66) b63 (neg2 b8)
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b92 : ¬ v 92 := u2x0 h.g8.c1437 b68
  have b90 : v 90 := u3x0 h.g7.c1420 b91 b92
  have b45 : ¬ v 45 := u8x0 (d3347 v h) b34 (neg2 b54) (neg2 b47) (neg2 b89) (neg2 b33) b78 b63
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b46 : v 46 := u3x2 h.g8.c1427 (neg2 b90) (neg2 b75)
  exact u3x3 (d1827 v h) (neg2 b43) (neg2 b46) (neg2 b8)

theorem d3349 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 67 ∨ v 59 ∨ v 49 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b46 : v 46 := u4x0 h.g6.c1230 b47 b67 b49
  exact u3x3 (d1791 v h) (neg2 b44) (neg2 b7) (neg2 b46)

theorem d3350 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 34 ∨ ¬ v 88 ∨ v 69 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b71 : ¬ v 71 := u4x3 h.g5.c974 b31 b63 b34
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d3351 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 31 ∨ ¬ v 47 ∨ ¬ v 88 ∨ ¬ v 33 ∨ v 78 ∨ v 63 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b55 : ¬ v 55 := u4x3 h.g3.c586 (neg2 b47) (neg2 b48) (neg2 b54)
  have b52 : ¬ v 52 := u4x2 h.g2.c517 (neg2 b31) (neg2 b33) (neg2 b54)
  exact u5x5 (d1990 v h) b52 (neg2 b88) b55 b63 b78

theorem d3352 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 59 ∨ ¬ v 33 ∨ ¬ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b8 : v 8 := u8x0 (d3346 v h) b59 (neg2 b66) b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b49 : ¬ v 49 := u7x0 (d3344 v h) (neg2 b66) b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b67 : ¬ v 67 := u3x1 h.g7.c1407 (neg2 b88) b24
  have b47 : v 47 := u5x0 (d3349 v h) b67 b59 b49 (neg2 b7)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b31 : v 31 := u5x0 (d3350 v h) b34 (neg2 b88) b69 b63
  have b54 : ¬ v 54 := u8x0 (d3351 v h) (neg2 b31) (neg2 b47) (neg2 b88) (neg2 b33) b78 b63 (neg2 b48)
  have b61 : v 61 := u8x0 (d3195 v h) b54 b67 b59 (neg2 b5) b89 (neg2 b66) (neg2 b7)
  have b12 : v 12 := u3x1 (d1862 v h) (neg2 b61) b6
  have b27 : ¬ v 27 := u3x0 (d1811 v h) (neg2 b22) (neg2 b12)
  have b68 : ¬ v 68 := u4x3 h.g5.c902 b24 (neg2 b66) b27
  have b53 : v 53 := u4x0 h.g7.c1336 b54 b67 b68
  have b52 : ¬ v 52 := u4x2 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b53)
  have b55 : ¬ v 55 := u4x3 h.g1.c269 (neg2 b8) (neg2 b12) (neg2 b53)
  exact u5x5 (d1990 v h) b52 (neg2 b88) b55 b63 b78

theorem d3353 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 33 ∨ ¬ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b49 : ¬ v 49 := u7x0 (d3344 v h) (neg2 b66) b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b8 : v 8 := u8x0 (d3346 v h) b59 (neg2 b66) b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b89 : v 89 := u9x0 (d3352 v h) b59 (neg2 b33) (neg2 b66) b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b47 : v 47 := u6x0 (d2014 v h) b59 b61 (neg2 b89) b24 (neg2 b66)
  have b54 : v 54 := u8x0 (d3184 v h) (neg2 b5) (neg2 b7) b6 (neg2 b89) (neg2 b66) b63 (neg2 b8)
  have b91 : v 91 := u10x1 (d3348 v h) (neg2 b89) b59 (neg2 b33) (neg2 b66) b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b45 : ¬ v 45 := u8x0 (d3347 v h) b34 (neg2 b54) (neg2 b47) (neg2 b89) (neg2 b33) b78 b63
  have b28 : v 28 := u4x3 h.g4.c891 b24 b63 (neg2 b67)
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b14 : ¬ v 14 := u3x1 (d1812 v h) (neg2 b28) (neg2 b22)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b12 : v 12 := u4x2 h.g4.c705 b6 b63 b14
  exact u3x3 (d1829 v h) (neg2 b48) (neg2 b43) (neg2 b12)

theorem d3354 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : ¬ v 49 := u7x0 (d3344 v h) (neg2 b66) b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b59 : v 59 := u8x0 (d3353 v h) (neg2 b33) (neg2 b66) b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : ¬ v 88 := u3x0 h.g7.c1406 (neg2 b59) b6
  have b14 : v 14 := u4x3 h.g3.c702 b6 b63 (neg2 b59)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b28 : ¬ v 28 := u3x0 (d1812 v h) (neg2 b14) (neg2 b22)
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b67 : ¬ v 67 := u4x2 h.g5.c900 b24 (neg2 b66) b28
  have b27 : v 27 := u4x2 h.g5.c903 b24 (neg2 b66) b28
  have b8 : v 8 := u3x2 (d1867 v h) (neg2 b59) b68
  have b43 : ¬ v 43 := u4x2 h.g2.c425 (neg2 b22) (neg2 b27) (neg2 b48)
  have b54 : v 54 := u8x1 (d3183 v h) (neg2 b14) (neg2 b5) (neg2 b7) (neg2 b89) (neg2 b66) b63 (neg2 b8)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  have b46 : ¬ v 46 := u4x3 h.g0.c117 (neg2 b5) (neg2 b7) (neg2 b45)
  have b47 : v 47 := u4x1 h.g6.c1230 b46 b67 b49
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  exact u8x8 (d3347 v h) (neg2 b45) b34 (neg2 b54) (neg2 b47) (neg2 b89) (neg2 b33) b78 b63

theorem d3355 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b66 : v 66 := u6x0 (d3333 v h) b6 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b33 : ¬ v 33 := u7x0 (d3354 v h) (neg2 b66) b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b32 : ¬ v 32 := u6x0 (d3315 v h) b33 b6 (neg2 b5) b87 (neg2 b7)
  have b89 : ¬ v 89 := u6x3 (d3201 v h) (neg2 b5) (neg2 b66) b6 b33 (neg2 b7)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b67 : ¬ v 67 := u3x1 h.g7.c1407 (neg2 b88) b24
  have b61 : v 61 := u8x0 (d3208 v h) b67 b69 b6 (neg2 b5) (neg2 b88) b33 (neg2 b7)
  have b68 : v 68 := u4x3 h.g5.c1012 b32 b33 b67
  have b12 : v 12 := u3x1 (d1862 v h) (neg2 b61) b6
  have b27 : v 27 := u4x2 h.g4.c893 b24 b63 (neg2 b68)
  exact u3x3 (d1811 v h) (neg2 b27) (neg2 b22) (neg2 b12)

theorem d3356 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 61 ∨ ¬ v 33 ∨ ¬ v 89 ∨ v 59 ∨ v 75 ∨ v 66 ∨ v 8 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b44 : v 44 := u4x0 h.g6.c1174 b47 b59 b61
  have b92 : ¬ v 92 := u10x2 (d3241 v h) (neg2 b89) b47 b8 (neg2 b33) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b45 : ¬ v 45 := u3x2 (d1790 v h) (neg2 b44) (neg2 b5)
  have b46 : ¬ v 46 := u3x2 (d1791 v h) (neg2 b44) (neg2 b7)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d3357 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 33 ∨ ¬ v 49 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  exact u6x6 (d3243 v h) b35 b34 b66 (neg2 b5) b63 (neg2 b7)

theorem d3358 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 12 ∨ ¬ v 89 ∨ ¬ v 49 ∨ ¬ v 6 ∨ v 63 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : ¬ v 35 := u4x1 h.g2.c504 (neg2 b34) (neg2 b48) (neg2 b49)
  have b29 : ¬ v 29 := u3x2 (d1817 v h) (neg2 b34) (neg2 b12)
  have b31 : ¬ v 31 := u4x2 h.g0.c203 (neg2 b6) (neg2 b12) (neg2 b34)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  exact u5x5 (d1998 v h) b31 (neg2 b89) b35 b69 b63

theorem d3359 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 52 ∨ ¬ v 68 ∨ ¬ v 12 ∨ ¬ v 91 ∨ v 59 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b51 : ¬ v 51 := u3x2 (d1796 v h) (neg2 b5) (neg2 b52)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b26 : v 26 := u4x1 h.g4.c878 b23 b59 (neg2 b68)
  exact u9x9 (d1706 v h) (neg2 b52) b51 (neg2 b12) (neg2 b7) (neg2 b26) (neg2 b24) (neg2 b5) (neg2 b6) (neg2 b91)

theorem d3360 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 89 ∨ v 59 ∨ ¬ v 49 ∨ v 66 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b47 : ¬ v 47 := u8x0 (d3357 v h) (neg2 b33) (neg2 b49) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b92 : ¬ v 92 := u10x2 (d3241 v h) (neg2 b89) b47 b8 (neg2 b33) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b61 : v 61 := u12x1 (d3356 v h) b47 (neg2 b33) (neg2 b89) b59 b75 b66 b8 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u3x0 (d1865 v h) (neg2 b61) b8
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b45 : ¬ v 45 := u4x2 h.g1.c245 (neg2 b6) (neg2 b12) (neg2 b48)
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b34 : ¬ v 34 := u7x0 (d3358 v h) (neg2 b12) (neg2 b89) (neg2 b49) (neg2 b6) b63 (neg2 b48)
  have b35 : v 35 := u6x0 (d3243 v h) b34 b66 (neg2 b5) b63 (neg2 b7)
  have b32 : ¬ v 32 := u4x0 h.g2.c501 (neg2 b35) (neg2 b46) (neg2 b49)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b68 : v 68 := u4x3 h.g5.c1000 b32 b66 b34
  have b71 : ¬ v 71 := u4x3 h.g5.c1001 b32 b66 b34
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b52 : v 52 := u7x0 (d2089 v h) b63 (neg2 b49) (neg2 b46) (neg2 b91) (neg2 b89) b78
  have b24 : ¬ v 24 := u9x0 (d3359 v h) (neg2 b52) (neg2 b68) (neg2 b12) (neg2 b91) b59 (neg2 b6) (neg2 b5) (neg2 b7)
  exact u4x4 h.g4.c890 b24 b63 (neg2 b67) (neg2 b68)

theorem d3361 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ v 32 ∨ ¬ v 30 ∨ v 33 ∨ ¬ v 49 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b35 : ¬ v 35 := u4x1 h.g2.c494 (neg2 b30) (neg2 b44) (neg2 b49)
  have b34 : ¬ v 34 := u4x1 h.g2.c493 (neg2 b30) (neg2 b44) (neg2 b48)
  exact u4x4 h.g5.c1020 b32 b33 b34 b35

theorem d3362 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 33 ∨ ¬ v 89 ∨ v 59 ∨ ¬ v 49 ∨ v 66 ∨ v 8 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b32 : ¬ v 32 := u3x1 (d1779 v h) (neg2 b7) (neg2 b30)
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b44 : ¬ v 44 := u6x0 (d3361 v h) b32 (neg2 b30) b33 (neg2 b49) (neg2 b48)
  have b47 : v 47 := u4x1 h.g6.c1174 b44 b59 b61
  have b92 : ¬ v 92 := u13x0 (d3297 v h) (neg2 b47) b61 (neg2 b89) b32 b8 (neg2 b49) b33 b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b64 : v 64 := u6x0 (d1709 v h) (neg2 b91) b32 b63 (neg2 b69) (neg2 b29)
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b19 : v 19 := u5x1 (d2216 v h) (neg2 b65) (neg2 b64) (neg2 b30) (neg2 b29)
  have b18 : v 18 := u4x0 (d1911 v h) b90 (neg2 b64) (neg2 b65)
  have b39 : ¬ v 39 := u7x0 (d3235 v h) (neg2 b19) (neg2 b18) (neg2 b89) b61 (neg2 b5) (neg2 b7)
  have b46 : ¬ v 46 := u4x2 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b47)
  have b45 : ¬ v 45 := u7x1 (d2463 v h) b39 (neg2 b48) b72 b66 (neg2 b89) (neg2 b91)
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d3363 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 59 ∨ ¬ v 49 ∨ v 66 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b33 : ¬ v 33 := u10x0 (d3360 v h) (neg2 b89) b59 (neg2 b49) b66 (neg2 b6) (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b61 : v 61 := u11x0 (d3362 v h) b33 (neg2 b89) b59 (neg2 b49) b66 b8 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b67 : v 67 := u3x0 (d1865 v h) (neg2 b61) b8
  have b92 : ¬ v 92 := u3x0 h.g8.c1439 (neg2 b61) b8
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b45 : ¬ v 45 := u4x2 h.g1.c245 (neg2 b6) (neg2 b12) (neg2 b48)
  have b34 : ¬ v 34 := u7x0 (d3358 v h) (neg2 b12) (neg2 b89) (neg2 b49) (neg2 b6) b63 (neg2 b48)
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b35 : v 35 := u6x0 (d3243 v h) b34 b66 (neg2 b5) b63 (neg2 b7)
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b32 : ¬ v 32 := u4x0 h.g2.c501 (neg2 b35) (neg2 b46) (neg2 b49)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b71 : ¬ v 71 := u4x3 h.g5.c1019 b32 b33 b34
  have b68 : v 68 := u4x3 h.g5.c1018 b32 b33 b34
  have b30 : v 30 := u4x0 (d2290 v h) b33 b70 b59
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b52 : ¬ v 52 := u9x1 (d3359 v h) (neg2 b24) (neg2 b68) (neg2 b12) (neg2 b91) b59 (neg2 b6) (neg2 b5) (neg2 b7)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  exact u7x7 (d2089 v h) b52 b63 (neg2 b49) (neg2 b46) (neg2 b91) (neg2 b89) b78

theorem d3364 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 33 ∨ ¬ v 88 ∨ v 59 ∨ v 75 ∨ ¬ v 49 ∨ v 66 ∨ v 90 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b47 : ¬ v 47 := u8x0 (d3357 v h) (neg2 b33) (neg2 b49) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b44 : v 44 := u4x0 h.g6.c1174 b47 b59 b61
  have b45 : ¬ v 45 := u3x2 (d1790 v h) (neg2 b44) (neg2 b5)
  have b46 : ¬ v 46 := u3x2 (d1791 v h) (neg2 b44) (neg2 b7)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b67 : v 67 := u4x2 h.g6.c1211 b46 b66 (neg2 b77)
  have b92 : ¬ v 92 := u3x0 h.g8.c1443 (neg2 b77) b46
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b31 : ¬ v 31 := u5x0 (d2638 v h) (neg2 b24) b59 (neg2 b5) b61
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b34 : ¬ v 34 := u13x0 (d3260 v h) (neg2 b88) b70 (neg2 b44) b47 b59 (neg2 b91) (neg2 b33) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b19 : v 19 := u4x1 h.g4.c796 b16 b59 b61
  have b32 : v 32 := u9x0 (d3253 v h) b34 (neg2 b44) (neg2 b49) (neg2 b91) b66 (neg2 b5) b63 (neg2 b7)
  exact u4x4 h.g1.c310 (neg2 b18) (neg2 b19) (neg2 b32) (neg2 b33)

theorem d3365 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 59 ∨ ¬ v 49 ∨ v 66 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u9x0 (d3363 v h) b59 (neg2 b49) b66 (neg2 b6) (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b47 : ¬ v 47 := u8x0 (d3357 v h) (neg2 b33) (neg2 b49) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b61 : v 61 := u12x0 (d3364 v h) (neg2 b33) (neg2 b88) b59 b75 (neg2 b49) b66 b90 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b92 : ¬ v 92 := u3x0 h.g8.c1439 (neg2 b61) b8
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b45 : ¬ v 45 := u4x2 h.g1.c245 (neg2 b6) (neg2 b12) (neg2 b48)
  have b73 : ¬ v 73 := u5x0 (d2227 v h) (neg2 b88) (neg2 b5) (neg2 b7) (neg2 b91)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b44 : v 44 := u4x0 h.g6.c1175 b47 b59 (neg2 b77)
  have b42 : ¬ v 42 := u9x0 (d3248 v h) b73 (neg2 b44) (neg2 b49) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b41 : v 41 := u6x0 (d3252 v h) b42 b66 (neg2 b5) b63 (neg2 b7)
  have b34 : ¬ v 34 := u7x1 (d3251 v h) (neg2 b41) b42 (neg2 b44) b59 (neg2 b33) (neg2 b48)
  have b35 : v 35 := u6x0 (d3243 v h) b34 b66 (neg2 b5) b63 (neg2 b7)
  have b32 : v 32 := u9x0 (d3253 v h) b34 (neg2 b44) (neg2 b49) (neg2 b91) b66 (neg2 b5) b63 (neg2 b7)
  have b30 : ¬ v 30 := u4x0 h.g2.c494 (neg2 b35) (neg2 b44) (neg2 b49)
  have b31 : ¬ v 31 := u4x2 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b32)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  exact u5x5 (d3350 v h) b31 b34 (neg2 b88) b69 b63

theorem d3366 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 59 ∨ ¬ v 49 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b6 : v 6 := u5x0 (d3355 v h) (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b89 : ¬ v 89 := u9x0 (d3363 v h) b59 (neg2 b49) b66 (neg2 b6) (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b33 : ¬ v 33 := u9x0 (d3365 v h) b59 (neg2 b49) b66 (neg2 b6) (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b32 : ¬ v 32 := u6x0 (d3224 v h) b33 b59 (neg2 b88) (neg2 b5) (neg2 b7)
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b44 : ¬ v 44 := u6x0 (d3361 v h) b32 (neg2 b30) b33 (neg2 b49) (neg2 b48)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b47 : v 47 := u4x1 h.g6.c1174 b44 b59 b61
  have b91 : ¬ v 91 := u13x3 (d3305 v h) b61 (neg2 b30) b70 (neg2 b47) b59 (neg2 b88) b75 b66 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b65 : ¬ v 65 := u11x0 (d3301 v h) b72 b61 (neg2 b92) b59 (neg2 b88) b75 (neg2 b49) b66 (neg2 b5) (neg2 b7)
  have b34 : v 34 := u4x2 h.g5.c973 b31 b63 b65
  have b12 : ¬ v 12 := u3x1 (d1817 v h) (neg2 b34) (neg2 b29)
  have b74 : ¬ v 74 := u10x0 (d3304 v h) (neg2 b34) (neg2 b30) (neg2 b47) b59 b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  exact u7x7 (d1619 v h) (neg2 b73) (neg2 b6) (neg2 b14) (neg2 b7) (neg2 b5) (neg2 b88) b66

theorem d3367 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 47 ∨ ¬ v 77 ∨ ¬ v 30 ∨ ¬ v 91 ∨ ¬ v 24 ∨ ¬ v 12 ∨ ¬ v 88 ∨ v 59 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b73 : ¬ v 73 := u5x0 (d2227 v h) (neg2 b88) (neg2 b5) (neg2 b7) (neg2 b91)
  have b6 : v 6 := u5x0 (d3355 v h) (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b45 : ¬ v 45 := u4x2 h.g1.c245 (neg2 b6) (neg2 b12) (neg2 b48)
  have b74 : ¬ v 74 := u10x0 (d3304 v h) (neg2 b34) (neg2 b30) (neg2 b47) b59 b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b72 : v 72 := u3x0 h.g8.c1446 b73 b74
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b37 : v 37 := u2x1 (d1882 v h) (neg2 b72)
  have b78 : ¬ v 78 := u2x0 (d1616 v h) (neg2 b72)
  have b41 : ¬ v 41 := u3x0 (d1823 v h) (neg2 b12) (neg2 b36)
  have b39 : ¬ v 39 := u3x1 (d1785 v h) (neg2 b37) (neg2 b7)
  have b54 : v 54 := u9x0 (d2302 v h) b78 (neg2 b88) (neg2 b60) (neg2 b34) (neg2 b91) b63 (neg2 b30) b59
  have b68 : v 68 := u4x3 h.g6.c1108 b39 b66 b41
  have b52 : v 52 := u7x2 (d1575 v h) (neg2 b77) b63 b45 (neg2 b47) (neg2 b54) b78
  exact u9x9 (d3359 v h) (neg2 b24) (neg2 b52) (neg2 b68) (neg2 b12) (neg2 b91) b59 (neg2 b6) (neg2 b5) (neg2 b7)

theorem d3368 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 49 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b6 : v 6 := u5x0 (d3355 v h) (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u9x0 (d3363 v h) b59 (neg2 b49) b66 (neg2 b6) (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b33 : ¬ v 33 := u9x0 (d3365 v h) b59 (neg2 b49) b66 (neg2 b6) (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b32 : ¬ v 32 := u6x0 (d3224 v h) b33 b59 (neg2 b88) (neg2 b5) (neg2 b7)
  have b61 : v 61 := u8x0 (d3366 v h) b59 (neg2 b49) b66 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b67 : v 67 := u3x0 (d1865 v h) (neg2 b61) b8
  have b92 : ¬ v 92 := u3x0 h.g8.c1439 (neg2 b61) b8
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b45 : ¬ v 45 := u4x2 h.g1.c245 (neg2 b6) (neg2 b12) (neg2 b48)
  have b73 : ¬ v 73 := u5x0 (d2227 v h) (neg2 b88) (neg2 b5) (neg2 b7) (neg2 b91)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b30 : v 30 := u4x0 (d2290 v h) b33 b70 b59
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b44 : ¬ v 44 := u6x0 (d3361 v h) b32 (neg2 b30) b33 (neg2 b49) (neg2 b48)
  have b47 : v 47 := u4x1 h.g6.c1175 b44 b59 (neg2 b77)
  have b34 : ¬ v 34 := u14x0 (d3367 v h) (neg2 b47) (neg2 b77) (neg2 b30) (neg2 b91) (neg2 b24) (neg2 b12) (neg2 b88) b59 b66 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b68 : v 68 := u4x3 h.g5.c1018 b32 b33 b34
  have b69 : v 69 := u5x3 (d3350 v h) b31 b34 (neg2 b88) b63
  have b52 : ¬ v 52 := u9x1 (d3359 v h) (neg2 b24) (neg2 b68) (neg2 b12) (neg2 b91) b59 (neg2 b6) (neg2 b5) (neg2 b7)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b79 : ¬ v 79 := u3x1 h.g7.c1411 (neg2 b88) b52
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b55 : v 55 := u5x2 (d1990 v h) b52 (neg2 b88) b63 b78
  have b54 : ¬ v 54 := u7x5 (d1575 v h) (neg2 b77) b63 b52 b45 (neg2 b47) b78
  have b41 : v 41 := u6x0 (d2660 v h) (neg2 b74) b63 (neg2 b7) (neg2 b5) b66
  have b51 : v 51 := u4x0 h.g6.c1283 b54 b59 (neg2 b80)
  have b40 : ¬ v 40 := u4x0 h.g3.c544 (neg2 b41) (neg2 b47) (neg2 b48)
  have b37 : ¬ v 37 := u4x0 h.g3.c556 (neg2 b41) (neg2 b51) (neg2 b55)
  exact u4x4 h.g5.c1067 b37 b40 b59 (neg2 b74)

theorem d3369 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 46 ∨ ¬ v 92 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b39 : v 39 := u3x2 h.g8.c1442 (neg2 b92) (neg2 b74)
  have b41 : v 41 := u6x0 (d2660 v h) (neg2 b74) b63 (neg2 b7) (neg2 b5) b66
  exact u4x4 h.g3.c542 (neg2 b39) (neg2 b41) (neg2 b46) (neg2 b48)

theorem d3370 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 92 ∨ v 61 ∨ ¬ v 14 ∨ ¬ v 49 ∨ v 66 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b45 : ¬ v 45 := u4x2 h.g1.c246 (neg2 b6) (neg2 b14) (neg2 b49)
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b47 : ¬ v 47 := u8x0 (d3357 v h) (neg2 b33) (neg2 b49) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b89 : ¬ v 89 := u10x0 (d3241 v h) b47 (neg2 b92) b8 (neg2 b33) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b76 : ¬ v 76 := u6x2 (d2414 v h) b45 b89 (neg2 b7) b47 (neg2 b92)
  have b73 : ¬ v 73 := u7x0 (d1619 v h) (neg2 b6) (neg2 b14) (neg2 b7) (neg2 b5) (neg2 b88) b66
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b46 : v 46 := u3x2 h.g8.c1443 (neg2 b92) (neg2 b77)
  have b74 : ¬ v 74 := u8x0 (d3369 v h) (neg2 b46) (neg2 b92) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b72 : v 72 := u3x0 h.g8.c1446 b73 b74
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b37 : v 37 := u2x1 (d1882 v h) (neg2 b72)
  have b69 : ¬ v 69 := u2x0 (d3285 v h) (neg2 b72)
  have b42 : ¬ v 42 := u3x1 (d1824 v h) (neg2 b36) (neg2 b14)
  have b39 : ¬ v 39 := u3x1 (d1785 v h) (neg2 b37) (neg2 b7)
  have b67 : v 67 := u4x2 h.g6.c1113 b39 (neg2 b72) b42
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b31 : ¬ v 31 := u6x1 (d3210 v h) (neg2 b24) (neg2 b33) (neg2 b67) b61 (neg2 b5)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b34 : v 34 := u5x1 (d3350 v h) b31 (neg2 b88) b69 b63
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b32 : ¬ v 32 := u4x0 h.g2.c500 (neg2 b34) (neg2 b46) (neg2 b48)
  exact u3x3 h.g8.c1441 (neg2 b92) (neg2 b71) b32

theorem d3371 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 44 ∨ ¬ v 89 ∨ ¬ v 92 ∨ ¬ v 49 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b35 : ¬ v 35 := u4x1 h.g2.c504 (neg2 b34) (neg2 b48) (neg2 b49)
  have b30 : ¬ v 30 := u4x0 h.g2.c493 (neg2 b34) (neg2 b44) (neg2 b48)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b31 : v 31 := u5x0 (d1998 v h) (neg2 b89) b35 b69 b63
  have b32 : v 32 := u5x0 (d3041 v h) b35 b69 b66 (neg2 b92)
  exact u4x4 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31) (neg2 b32)

theorem d3372 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 89 ∨ v 33 ∨ ¬ v 92 ∨ v 61 ∨ ¬ v 49 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b34 : ¬ v 34 := u10x0 (d3371 v h) (neg2 b44) (neg2 b89) (neg2 b92) (neg2 b49) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b30 : v 30 := u4x0 h.g5.c964 b33 b34 b61
  have b32 : ¬ v 32 := u3x1 (d1779 v h) (neg2 b7) (neg2 b30)
  exact u6x6 (d3361 v h) (neg2 b44) b32 (neg2 b30) b33 (neg2 b49) (neg2 b48)

theorem d3373 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 89 ∨ v 61 ∨ ¬ v 92 ∨ ¬ v 48 ∨ v 8 ∨ ¬ v 49 ∨ v 33 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b32 : v 32 := u13x4 (d3297 v h) (neg2 b92) (neg2 b47) b61 (neg2 b89) b8 (neg2 b49) b33 b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b30 : ¬ v 30 := u3x2 (d1779 v h) (neg2 b7) (neg2 b32)
  have b31 : ¬ v 31 := u4x2 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b32)
  have b71 : v 71 := u4x1 (d2979 v h) b30 b61 b33
  exact u3x3 h.g7.c1416 (neg2 b89) (neg2 b71) b31

theorem d3374 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 33 ∨ ¬ v 92 ∨ v 45 ∨ v 61 ∨ ¬ v 49 ∨ v 66 ∨ v 8 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b44 : ¬ v 44 := u11x0 (d3372 v h) (neg2 b89) b33 (neg2 b92) b61 (neg2 b49) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b47 : v 47 := u4x1 h.g6.c1177 b44 (neg2 b76) b61
  exact u12x12 (d3373 v h) (neg2 b47) (neg2 b89) b61 (neg2 b92) (neg2 b48) b8 (neg2 b49) b33 b66 (neg2 b5) b63 (neg2 b7)

theorem d3375 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u5x0 (d3355 v h) (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b59 : v 59 := u7x0 (d3368 v h) (neg2 b49) b66 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b61 : ¬ v 61 := u3x1 (d1868 v h) (neg2 b59) b8
  have b91 : ¬ v 91 := u3x0 h.g8.c1431 (neg2 b59) b8
  have b45 : ¬ v 45 := u4x2 h.g1.c246 (neg2 b6) (neg2 b14) (neg2 b49)
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b33 : ¬ v 33 := u11x0 (d3370 v h) (neg2 b92) b61 (neg2 b14) (neg2 b49) b66 (neg2 b6) (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b89 : ¬ v 89 := u12x0 (d3374 v h) b33 (neg2 b92) b45 b61 (neg2 b49) b66 b8 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b73 : ¬ v 73 := u7x0 (d1619 v h) (neg2 b6) (neg2 b14) (neg2 b7) (neg2 b5) (neg2 b88) b66
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b46 : v 46 := u3x2 h.g8.c1443 (neg2 b92) (neg2 b77)
  have b74 : ¬ v 74 := u8x0 (d3369 v h) (neg2 b46) (neg2 b92) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b72 : v 72 := u3x0 h.g8.c1446 b73 b74
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b37 : v 37 := u2x1 (d1882 v h) (neg2 b72)
  have b69 : ¬ v 69 := u2x0 (d3285 v h) (neg2 b72)
  have b42 : ¬ v 42 := u3x1 (d1824 v h) (neg2 b36) (neg2 b14)
  have b39 : ¬ v 39 := u3x1 (d1785 v h) (neg2 b37) (neg2 b7)
  have b67 : v 67 := u4x2 h.g6.c1113 b39 (neg2 b72) b42
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b26 : v 26 := u4x1 h.g4.c880 b23 (neg2 b67) b61
  have b70 : ¬ v 70 := u6x0 (d1625 v h) (neg2 b5) (neg2 b88) (neg2 b26) (neg2 b24) b61
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b30 : ¬ v 30 := u3x2 (d1779 v h) (neg2 b7) (neg2 b32)
  have b34 : ¬ v 34 := u4x1 h.g2.c500 (neg2 b32) (neg2 b46) (neg2 b48)
  exact u4x4 h.g5.c964 b30 b33 b34 b61

end Cached8101.ThreeBackup
