import PEqualNP.Research.L_meta_8101.L_meta_8101_ThreeRup04

namespace Cached8101.ThreeBackup

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d3376 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 89 ∨ ¬ v 33 ∨ v 61 ∨ v 66 ∨ v 8 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b47 : ¬ v 47 := u10x1 (d3245 v h) (neg2 b89) b61 (neg2 b92) (neg2 b33) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  exact u10x10 (d3241 v h) (neg2 b89) b47 (neg2 b92) b8 (neg2 b33) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)

theorem d3377 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 89 ∨ ¬ v 33 ∨ v 61 ∨ v 59 ∨ v 49 ∨ v 66 ∨ v 8 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b92 : ¬ v 92 := u10x0 (d3376 v h) (neg2 b89) (neg2 b33) b61 b66 b8 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b75 : v 75 := u12x5 (d3356 v h) b47 b61 (neg2 b33) (neg2 b89) b59 b66 b8 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b64 : v 64 := u3x0 (d2560 v h) (neg2 b48) (neg2 b75)
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b18 : v 18 := u4x0 (d1911 v h) b90 (neg2 b64) (neg2 b65)
  have b68 : v 68 := u3x0 (d1870 v h) b12 b8
  have b32 : ¬ v 32 := u4x2 h.g1.c310 (neg2 b18) (neg2 b19) (neg2 b33)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b31 : ¬ v 31 := u5x0 (d2638 v h) (neg2 b24) b59 (neg2 b5) b61
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  exact u3x3 h.g7.c1416 (neg2 b89) (neg2 b71) b31

theorem d3378 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 89 ∨ v 59 ∨ v 49 ∨ v 8 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b12 : ¬ v 12 := u4x1 h.g1.c245 (neg2 b6) (neg2 b45) (neg2 b48)
  have b68 : ¬ v 68 := u6x0 (d2679 v h) (neg2 b45) b49 (neg2 b89) b59 (neg2 b5)
  exact u3x3 (d1870 v h) b68 b12 b8

theorem d3379 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 33 ∨ v 61 ∨ v 59 ∨ v 49 ∨ v 66 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b92 : ¬ v 92 := u10x0 (d3376 v h) (neg2 b89) (neg2 b33) b61 b66 b8 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b47 : v 47 := u12x0 (d3377 v h) (neg2 b89) (neg2 b33) b61 b59 b49 b66 b8 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b45 : ¬ v 45 := u8x0 (d3378 v h) (neg2 b89) b59 b49 b8 (neg2 b6) (neg2 b5) (neg2 b48)
  have b64 : v 64 := u4x2 h.g6.c1185 b45 b63 b49
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b18 : v 18 := u4x0 (d1911 v h) b90 (neg2 b64) (neg2 b65)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b32 : ¬ v 32 := u6x1 (d2861 v h) (neg2 b18) (neg2 b65) b59 (neg2 b33) (neg2 b7)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b71 : ¬ v 71 := u4x3 h.g5.c1001 b32 b66 b34
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d3380 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 92 ∨ ¬ v 88 ∨ ¬ v 33 ∨ v 59 ∨ v 49 ∨ v 66 ∨ v 8 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b44 : ¬ v 44 := u3x0 (d1791 v h) (neg2 b7) (neg2 b46)
  have b65 : ¬ v 65 := u6x3 (d2307 v h) (neg2 b46) (neg2 b5) (neg2 b7) (neg2 b92) b59
  have b47 : v 47 := u4x1 h.g6.c1176 b44 b59 b49
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b35 : v 35 := u6x0 (d3243 v h) b34 b66 (neg2 b5) b63 (neg2 b7)
  have b31 : v 31 := u4x0 h.g5.c973 b63 b34 b65
  exact u8x8 (d2284 v h) b8 (neg2 b92) (neg2 b35) b66 (neg2 b31) (neg2 b5) (neg2 b7) (neg2 b88)

theorem d3381 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 33 ∨ v 61 ∨ v 59 ∨ v 49 ∨ v 66 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u11x0 (d3379 v h) (neg2 b33) b61 b59 b49 b66 (neg2 b6) (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b46 : ¬ v 46 := u12x0 (d3380 v h) (neg2 b92) (neg2 b88) (neg2 b33) b59 b49 b66 b8 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b67 : v 67 := u4x2 h.g6.c1212 b46 b66 b49
  have b12 : ¬ v 12 := u5x3 (d1587 v h) b46 b66 b49 (neg2 b92)
  have b75 : v 75 := u5x1 (d3320 v h) b46 (neg2 b92) b49 b66
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  have b31 : ¬ v 31 := u5x0 (d2638 v h) (neg2 b24) b59 (neg2 b5) b61
  have b73 : ¬ v 73 := u7x0 (d1619 v h) (neg2 b6) (neg2 b14) (neg2 b7) (neg2 b5) (neg2 b88) b66
  have b52 : ¬ v 52 := u6x0 (d2292 v h) (neg2 b26) b61 (neg2 b24) (neg2 b5) b59
  have b70 : ¬ v 70 := u6x0 (d1625 v h) (neg2 b5) (neg2 b88) (neg2 b26) (neg2 b24) b61
  have b34 : v 34 := u5x1 (d3350 v h) b31 (neg2 b88) b69 b63
  exact u13x13 (d3257 v h) (neg2 b34) b52 b73 (neg2 b88) b70 (neg2 b44) b59 (neg2 b33) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)

theorem d3382 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 91 ∨ ¬ v 88 ∨ ¬ v 33 ∨ v 61 ∨ v 59 ∨ v 49 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b26 : v 26 := u4x1 h.g4.c877 b23 b59 b61
  have b52 : ¬ v 52 := u6x0 (d2292 v h) (neg2 b26) b61 (neg2 b24) (neg2 b5) b59
  have b31 : ¬ v 31 := u5x0 (d2638 v h) (neg2 b24) b59 (neg2 b5) b61
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b73 : ¬ v 73 := u5x0 (d2227 v h) (neg2 b88) (neg2 b5) (neg2 b7) (neg2 b91)
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b34 : ¬ v 34 := u13x0 (d3260 v h) (neg2 b88) b70 (neg2 b44) b47 b59 (neg2 b91) (neg2 b33) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b35 : v 35 := u6x0 (d3243 v h) b34 b66 (neg2 b5) b63 (neg2 b7)
  have b69 : v 69 := u5x3 (d3350 v h) b31 b34 (neg2 b88) b63
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b42 : ¬ v 42 := u6x0 (d3258 v h) (neg2 b30) (neg2 b35) b61 b59 (neg2 b33)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b55 : v 55 := u5x2 (d1990 v h) b52 (neg2 b88) b63 b78
  have b54 : v 54 := u8x1 (d2230 v h) b52 (neg2 b88) (neg2 b44) b59 (neg2 b48) b78 b63
  have b41 : v 41 := u6x0 (d3252 v h) b42 b66 (neg2 b5) b63 (neg2 b7)
  have b40 : ¬ v 40 := u4x0 h.g3.c565 (neg2 b41) (neg2 b54) (neg2 b55)
  have b37 : ¬ v 37 := u4x0 h.g3.c535 (neg2 b41) (neg2 b44) (neg2 b48)
  exact u4x4 h.g5.c1067 b37 b40 b59 (neg2 b74)

theorem d3383 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 61 ∨ v 59 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b49 : ¬ v 49 := u6x0 (d3375 v h) b66 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b6 : v 6 := u5x0 (d3355 v h) (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b89 : ¬ v 89 := u11x0 (d3379 v h) (neg2 b33) b61 b59 b49 b66 (neg2 b6) (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b92 : ¬ v 92 := u11x0 (d3381 v h) (neg2 b33) b61 b59 b49 b66 (neg2 b6) (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b31 : ¬ v 31 := u5x0 (d2638 v h) (neg2 b24) b59 (neg2 b5) b61
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b47 : v 47 := u12x0 (d3382 v h) (neg2 b91) (neg2 b88) (neg2 b33) b61 b59 b49 b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b69 : v 69 := u5x3 (d3350 v h) b31 b34 (neg2 b88) b63
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b75 : ¬ v 75 := u2x1 (d2864 v h) (neg2 b69)
  exact u13x13 (d3305 v h) b61 (neg2 b30) b70 (neg2 b91) (neg2 b47) b59 (neg2 b88) b75 b66 (neg2 b5) b63 (neg2 b7) (neg2 b60)

theorem d3384 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 30 ∨ v 61 ∨ v 59 ∨ v 49 ∨ v 66 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b32 : ¬ v 32 := u3x1 (d1779 v h) (neg2 b7) (neg2 b30)
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b45 : ¬ v 45 := u8x0 (d3378 v h) (neg2 b89) b59 b49 b8 (neg2 b6) (neg2 b5) (neg2 b48)
  have b92 : ¬ v 92 := u11x4 (d3316 v h) b59 (neg2 b89) (neg2 b30) b61 b49 b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d3385 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 88 ∨ ¬ v 30 ∨ v 61 ∨ v 59 ∨ v 49 ∨ v 66 ∨ v 8 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b32 : ¬ v 32 := u3x1 (d1779 v h) (neg2 b7) (neg2 b30)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b65 : ¬ v 65 := u12x2 (d3327 v h) b59 (neg2 b30) b61 b71 (neg2 b92) b49 b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b75 : ¬ v 75 := u2x1 (d2864 v h) (neg2 b69)
  have b46 : ¬ v 46 := u9x6 (d2171 v h) b63 (neg2 b92) (neg2 b88) b65 b8 (neg2 b5) (neg2 b29) (neg2 b7)
  exact u5x5 (d3320 v h) b46 b75 (neg2 b92) b49 b66

theorem d3386 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ v 52 ∨ v 73 ∨ ¬ v 88 ∨ ¬ v 30 ∨ v 59 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b34 : ¬ v 34 := u4x1 h.g2.c493 (neg2 b30) (neg2 b44) (neg2 b48)
  have b69 : v 69 := u5x3 (d3350 v h) b31 b34 (neg2 b88) b63
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b55 : v 55 := u5x2 (d1990 v h) b52 (neg2 b88) b63 b78
  have b54 : v 54 := u8x1 (d2230 v h) b52 (neg2 b88) (neg2 b44) b59 (neg2 b48) b78 b63
  have b41 : v 41 := u6x0 (d2660 v h) (neg2 b74) b63 (neg2 b7) (neg2 b5) b66
  have b40 : ¬ v 40 := u4x0 h.g3.c565 (neg2 b41) (neg2 b54) (neg2 b55)
  have b37 : ¬ v 37 := u4x0 h.g3.c535 (neg2 b41) (neg2 b44) (neg2 b48)
  exact u4x4 h.g5.c1067 b37 b40 b59 (neg2 b74)

theorem d3387 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 59 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : ¬ v 49 := u6x0 (d3375 v h) b66 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b6 : v 6 := u5x0 (d3355 v h) (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b33 : ¬ v 33 := u8x0 (d3383 v h) b61 b59 b66 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b89 : ¬ v 89 := u11x0 (d3384 v h) (neg2 b30) b61 b59 b49 b66 (neg2 b6) (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b92 : ¬ v 92 := u12x0 (d3385 v h) (neg2 b88) (neg2 b30) b61 b59 b49 b66 b8 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b73 : ¬ v 73 := u5x0 (d2227 v h) (neg2 b88) (neg2 b5) (neg2 b7) (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b26 : v 26 := u4x1 h.g4.c877 b23 b59 b61
  have b52 : ¬ v 52 := u6x0 (d2292 v h) (neg2 b26) b61 (neg2 b24) (neg2 b5) b59
  have b44 : ¬ v 44 := u11x0 (d3386 v h) b52 b73 (neg2 b88) (neg2 b30) b59 b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b47 : v 47 := u4x1 h.g6.c1176 b44 b59 b49
  exact u13x13 (d3305 v h) b61 (neg2 b30) b70 (neg2 b91) (neg2 b47) b59 (neg2 b88) b75 b66 (neg2 b5) b63 (neg2 b7) (neg2 b60)

theorem d3388 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 44 ∨ ¬ v 24 ∨ ¬ v 88 ∨ ¬ v 91 ∨ ¬ v 12 ∨ v 59 ∨ v 66 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b73 : ¬ v 73 := u5x0 (d2227 v h) (neg2 b88) (neg2 b5) (neg2 b7) (neg2 b91)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b32 : ¬ v 32 := u3x1 (d1779 v h) (neg2 b7) (neg2 b30)
  have b52 : v 52 := u11x1 (d3386 v h) (neg2 b44) b73 (neg2 b88) (neg2 b30) b59 b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b68 : v 68 := u4x3 h.g5.c1000 b32 b66 b34
  exact u9x9 (d3359 v h) (neg2 b24) (neg2 b52) (neg2 b68) (neg2 b12) (neg2 b91) b59 (neg2 b6) (neg2 b5) (neg2 b7)

theorem d3389 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 44 ∨ v 47 ∨ ¬ v 33 ∨ ¬ v 88 ∨ ¬ v 91 ∨ ¬ v 12 ∨ v 59 ∨ v 66 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b70 : v 70 := u13x2 (d3260 v h) (neg2 b34) (neg2 b88) (neg2 b44) b47 b59 (neg2 b91) (neg2 b33) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b31 : ¬ v 31 := u4x2 h.g0.c203 (neg2 b6) (neg2 b12) (neg2 b34)
  exact u3x3 h.g7.c1408 (neg2 b88) (neg2 b70) b31

theorem d3390 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 33 ∨ v 59 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : v 6 := u5x0 (d3355 v h) (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b61 : v 61 := u7x0 (d3387 v h) b59 b66 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b67 : v 67 := u3x0 (d1865 v h) (neg2 b61) b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b45 : ¬ v 45 := u4x2 h.g1.c245 (neg2 b6) (neg2 b12) (neg2 b48)
  have b49 : ¬ v 49 := u6x0 (d3375 v h) b66 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b43 : ¬ v 43 := u3x1 (d1829 v h) (neg2 b48) (neg2 b12)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b89 : ¬ v 89 := u5x3 (d2007 v h) b45 b75 b49 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b92 : ¬ v 92 := u3x0 h.g8.c1439 (neg2 b61) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b69 : ¬ v 69 := u13x0 (d3388 v h) (neg2 b44) (neg2 b24) (neg2 b88) (neg2 b91) (neg2 b12) b59 b66 (neg2 b6) (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b34 : ¬ v 34 := u14x0 (d3389 v h) (neg2 b44) b47 (neg2 b33) (neg2 b88) (neg2 b91) (neg2 b12) b59 b66 (neg2 b6) (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b31 : v 31 := u5x0 (d3350 v h) b34 (neg2 b88) b69 b63
  have b32 : ¬ v 32 := u5x1 (d2249 v h) (neg2 b60) (neg2 b91) (neg2 b31) (neg2 b88)
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b68 : v 68 := u4x3 h.g5.c1000 b32 b66 b34
  exact u4x4 h.g4.c854 b22 b26 (neg2 b67) (neg2 b68)

theorem d3391 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 34 ∨ ¬ v 47 ∨ ¬ v 24 ∨ ¬ v 88 ∨ ¬ v 77 ∨ ¬ v 91 ∨ ¬ v 12 ∨ v 59 ∨ v 66 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b73 : ¬ v 73 := u5x0 (d2227 v h) (neg2 b88) (neg2 b5) (neg2 b7) (neg2 b91)
  have b45 : ¬ v 45 := u4x2 h.g1.c245 (neg2 b6) (neg2 b12) (neg2 b48)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b32 : ¬ v 32 := u3x1 (d1779 v h) (neg2 b7) (neg2 b30)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b68 : v 68 := u4x3 h.g5.c1000 b32 b66 b34
  have b41 : v 41 := u6x0 (d2660 v h) (neg2 b74) b63 (neg2 b7) (neg2 b5) b66
  have b52 : ¬ v 52 := u9x1 (d3359 v h) (neg2 b24) (neg2 b68) (neg2 b12) (neg2 b91) b59 (neg2 b6) (neg2 b5) (neg2 b7)
  have b40 : ¬ v 40 := u4x0 h.g3.c544 (neg2 b41) (neg2 b47) (neg2 b48)
  have b79 : ¬ v 79 := u3x1 h.g7.c1411 (neg2 b88) b52
  have b55 : v 55 := u5x2 (d1990 v h) b52 (neg2 b88) b63 b78
  have b54 : ¬ v 54 := u7x5 (d1575 v h) (neg2 b77) b63 b52 b45 (neg2 b47) b78
  have b37 : v 37 := u4x0 h.g5.c1067 b40 b59 (neg2 b74)
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b51 : ¬ v 51 := u4x2 h.g3.c556 (neg2 b37) (neg2 b41) (neg2 b55)
  exact u4x4 h.g6.c1283 b51 b54 b59 (neg2 b80)

theorem d3392 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 59 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : v 6 := u5x0 (d3355 v h) (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b61 : v 61 := u7x0 (d3387 v h) b59 b66 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b67 : v 67 := u3x0 (d1865 v h) (neg2 b61) b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b45 : ¬ v 45 := u4x2 h.g1.c245 (neg2 b6) (neg2 b12) (neg2 b48)
  have b49 : ¬ v 49 := u6x0 (d3375 v h) b66 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b43 : ¬ v 43 := u3x1 (d1829 v h) (neg2 b48) (neg2 b12)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b89 : ¬ v 89 := u5x3 (d2007 v h) b45 b75 b49 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  have b76 : ¬ v 76 := u4x2 h.g6.c1188 b45 b63 b49
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b92 : ¬ v 92 := u3x0 h.g8.c1439 (neg2 b61) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b47 : v 47 := u8x0 (d3390 v h) (neg2 b33) b59 b66 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b69 : ¬ v 69 := u15x0 (d3391 v h) b34 (neg2 b47) (neg2 b24) (neg2 b88) (neg2 b77) (neg2 b91) (neg2 b12) b59 b66 (neg2 b6) (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b31 : v 31 := u5x0 (d3350 v h) b34 (neg2 b88) b69 b63
  have b32 : ¬ v 32 := u5x1 (d2249 v h) (neg2 b60) (neg2 b91) (neg2 b31) (neg2 b88)
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b68 : v 68 := u4x3 h.g5.c1000 b32 b66 b34
  exact u4x4 h.g4.c854 b22 b26 (neg2 b67) (neg2 b68)

theorem d3393 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 30 ∨ ¬ v 24 ∨ ¬ v 88 ∨ ¬ v 91 ∨ ¬ v 12 ∨ v 59 ∨ v 66 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b69 : ¬ v 69 := u13x0 (d3388 v h) (neg2 b44) (neg2 b24) (neg2 b88) (neg2 b91) (neg2 b12) b59 b66 (neg2 b6) (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b34 : ¬ v 34 := u4x1 h.g2.c493 (neg2 b30) (neg2 b44) (neg2 b48)
  exact u5x5 (d3350 v h) b31 b34 (neg2 b88) b69 b63

theorem d3394 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : ¬ v 49 := u6x0 (d3375 v h) b66 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b6 : v 6 := u5x0 (d3355 v h) (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b61 : v 61 := u7x0 (d3387 v h) b59 b66 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b67 : v 67 := u3x0 (d1865 v h) (neg2 b61) b8
  have b92 : ¬ v 92 := u3x0 h.g8.c1439 (neg2 b61) b8
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b43 : ¬ v 43 := u3x1 (d1829 v h) (neg2 b48) (neg2 b12)
  have b45 : ¬ v 45 := u4x2 h.g1.c245 (neg2 b6) (neg2 b12) (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b76 : ¬ v 76 := u4x2 h.g6.c1188 b45 b63 b49
  have b89 : ¬ v 89 := u5x3 (d2007 v h) b45 b75 b49 b63
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b33 : ¬ v 33 := u7x0 (d3392 v h) b59 b66 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b32 : ¬ v 32 := u6x0 (d3224 v h) b33 b59 (neg2 b88) (neg2 b5) (neg2 b7)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b30 : v 30 := u4x0 (d2290 v h) b33 b70 b59
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b44 : ¬ v 44 := u13x0 (d3393 v h) (neg2 b30) (neg2 b24) (neg2 b88) (neg2 b91) (neg2 b12) b59 b66 (neg2 b6) (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b47 : v 47 := u4x1 h.g6.c1176 b44 b59 b49
  have b34 : ¬ v 34 := u14x0 (d3367 v h) (neg2 b47) (neg2 b77) (neg2 b30) (neg2 b91) (neg2 b24) (neg2 b12) (neg2 b88) b59 b66 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b69 : ¬ v 69 := u15x0 (d3391 v h) b34 (neg2 b47) (neg2 b24) (neg2 b88) (neg2 b77) (neg2 b91) (neg2 b12) b59 b66 (neg2 b6) (neg2 b5) b63 (neg2 b7) (neg2 b48)
  exact u5x5 (d3350 v h) b31 b34 (neg2 b88) b69 b63

theorem d3395 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 73 ∨ ¬ v 88 ∨ ¬ v 33 ∨ ¬ v 92 ∨ ¬ v 68 ∨ v 61 ∨ ¬ v 14 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b74 : ¬ v 74 := u8x0 (d3369 v h) (neg2 b46) (neg2 b92) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b72 : v 72 := u3x0 h.g8.c1446 b73 b74
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b37 : v 37 := u2x1 (d1882 v h) (neg2 b72)
  have b69 : ¬ v 69 := u2x0 (d3285 v h) (neg2 b72)
  have b42 : ¬ v 42 := u3x1 (d1824 v h) (neg2 b36) (neg2 b14)
  have b39 : ¬ v 39 := u3x1 (d1785 v h) (neg2 b37) (neg2 b7)
  have b67 : v 67 := u4x2 h.g6.c1113 b39 (neg2 b72) b42
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b31 : ¬ v 31 := u6x1 (d3210 v h) (neg2 b24) (neg2 b33) (neg2 b67) b61 (neg2 b5)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b34 : v 34 := u5x1 (d3350 v h) b31 (neg2 b88) b69 b63
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b32 : ¬ v 32 := u4x0 h.g2.c500 (neg2 b34) (neg2 b46) (neg2 b48)
  exact u3x3 h.g8.c1441 (neg2 b92) (neg2 b71) b32

theorem d3396 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 92 ∨ ¬ v 68 ∨ v 61 ∨ ¬ v 14 ∨ v 49 ∨ v 66 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u10x1 (d3376 v h) (neg2 b92) (neg2 b33) b61 b66 b8 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b73 : ¬ v 73 := u7x0 (d1619 v h) (neg2 b6) (neg2 b14) (neg2 b7) (neg2 b5) (neg2 b88) b66
  have b46 : ¬ v 46 := u13x0 (d3395 v h) b73 (neg2 b88) (neg2 b33) (neg2 b92) (neg2 b68) b61 (neg2 b14) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b67 : v 67 := u4x2 h.g6.c1212 b46 b66 b49
  have b75 : v 75 := u5x1 (d3320 v h) b46 (neg2 b92) b49 b66
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  have b31 : ¬ v 31 := u6x1 (d3210 v h) (neg2 b24) (neg2 b33) (neg2 b67) b61 (neg2 b5)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b70 : ¬ v 70 := u6x0 (d1625 v h) (neg2 b5) (neg2 b88) (neg2 b26) (neg2 b24) b61
  have b34 : v 34 := u5x1 (d3350 v h) b31 (neg2 b88) b69 b63
  have b39 : v 39 := u3x2 h.g8.c1442 (neg2 b92) (neg2 b74)
  have b41 : v 41 := u6x0 (d2660 v h) (neg2 b74) b63 (neg2 b7) (neg2 b5) b66
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b32 : ¬ v 32 := u4x0 h.g2.c479 (neg2 b34) (neg2 b39) (neg2 b41)
  exact u3x3 h.g8.c1441 (neg2 b92) (neg2 b71) b32

theorem d3397 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 89 ∨ ¬ v 92 ∨ ¬ v 5 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : v 31 := u3x2 h.g7.c1416 (neg2 b89) (neg2 b71)
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  exact u4x4 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31) (neg2 b32)

theorem d3398 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 33 ∨ ¬ v 92 ∨ v 61 ∨ v 49 ∨ v 66 ∨ v 8 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b71 : ¬ v 71 := u5x0 (d3397 v h) (neg2 b89) (neg2 b92) (neg2 b5) (neg2 b7)
  have b30 : v 30 := u4x0 (d2979 v h) b71 b61 b33
  have b32 : ¬ v 32 := u3x1 (d1779 v h) (neg2 b7) (neg2 b30)
  exact u11x11 (d3319 v h) (neg2 b89) (neg2 b30) (neg2 b92) b8 b49 b32 b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)

theorem d3399 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 73 ∨ ¬ v 88 ∨ v 33 ∨ ¬ v 92 ∨ ¬ v 68 ∨ v 61 ∨ ¬ v 14 ∨ v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b74 : ¬ v 74 := u8x0 (d3369 v h) (neg2 b46) (neg2 b92) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b72 : v 72 := u3x0 h.g8.c1446 b73 b74
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b37 : v 37 := u2x1 (d1882 v h) (neg2 b72)
  have b69 : ¬ v 69 := u2x0 (d3285 v h) (neg2 b72)
  have b42 : ¬ v 42 := u3x1 (d1824 v h) (neg2 b36) (neg2 b14)
  have b39 : ¬ v 39 := u3x1 (d1785 v h) (neg2 b37) (neg2 b7)
  have b67 : v 67 := u4x2 h.g6.c1113 b39 (neg2 b72) b42
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b26 : v 26 := u4x1 h.g4.c880 b23 (neg2 b67) b61
  have b70 : ¬ v 70 := u6x0 (d1625 v h) (neg2 b5) (neg2 b88) (neg2 b26) (neg2 b24) b61
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b30 : ¬ v 30 := u3x2 (d1779 v h) (neg2 b7) (neg2 b32)
  have b34 : ¬ v 34 := u4x1 h.g2.c500 (neg2 b32) (neg2 b46) (neg2 b48)
  exact u4x4 h.g5.c964 b30 b33 b34 b61

theorem d3400 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u5x0 (d3355 v h) (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b49 : ¬ v 49 := u6x0 (d3375 v h) b66 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b59 : v 59 := u6x0 (d3394 v h) b66 (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b61 : ¬ v 61 := u3x1 (d1868 v h) (neg2 b59) b8
  have b91 : ¬ v 91 := u3x0 h.g8.c1431 (neg2 b59) b8
  have b68 : v 68 := u3x1 (d1867 v h) (neg2 b59) b8
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b33 : ¬ v 33 := u12x0 (d3396 v h) (neg2 b92) (neg2 b68) b61 (neg2 b14) b49 b66 (neg2 b6) (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b89 : ¬ v 89 := u11x0 (d3398 v h) b33 (neg2 b92) b61 b49 b66 b8 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b73 : ¬ v 73 := u7x0 (d1619 v h) (neg2 b6) (neg2 b14) (neg2 b7) (neg2 b5) (neg2 b88) b66
  have b46 : ¬ v 46 := u13x0 (d3399 v h) b73 (neg2 b88) b33 (neg2 b92) (neg2 b68) b61 (neg2 b14) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b67 : v 67 := u4x2 h.g6.c1212 b46 b66 b49
  have b75 : v 75 := u5x1 (d3320 v h) b46 (neg2 b92) b49 b66
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b70 : ¬ v 70 := u6x0 (d1625 v h) (neg2 b5) (neg2 b88) (neg2 b26) (neg2 b24) b61
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b39 : v 39 := u3x2 h.g8.c1442 (neg2 b92) (neg2 b74)
  have b41 : v 41 := u6x0 (d2660 v h) (neg2 b74) b63 (neg2 b7) (neg2 b5) b66
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  exact u8x8 (d2280 v h) (neg2 b32) (neg2 b41) (neg2 b39) (neg2 b5) (neg2 b7) (neg2 b88) b69 b63

theorem d3401 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 66 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x1 (d1808 v h) (neg2 b22) (neg2 b6)
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b89 : ¬ v 89 := u3x0 h.g7.c1415 (neg2 b68) b24
  have b67 : ¬ v 67 := u4x2 h.g5.c899 b24 (neg2 b66) (neg2 b68)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b33 : ¬ v 33 := u10x3 (d3339 v h) b61 b89 b59 (neg2 b49) (neg2 b66) (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b14 : v 14 := u3x1 (d1866 v h) b67 b8
  have b32 : ¬ v 32 := u6x0 (d3224 v h) b33 b59 (neg2 b88) (neg2 b5) (neg2 b7)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b35 : v 35 := u4x3 h.g5.c1014 b32 b33 b67
  exact u5x5 (d1622 v h) (neg2 b35) b71 (neg2 b6) (neg2 b14) (neg2 b88)

theorem d3402 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 46 ∨ ¬ v 89 ∨ ¬ v 91 ∨ ¬ v 49 ∨ v 69 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : ¬ v 70 := u6x0 (d2732 v h) (neg2 b46) (neg2 b91) b31 (neg2 b49) b63
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d3403 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 59 ∨ ¬ v 66 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x1 (d1808 v h) (neg2 b22) (neg2 b6)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b92 : ¬ v 92 := u9x0 (d3401 v h) (neg2 b49) b59 (neg2 b66) (neg2 b6) (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b68 : ¬ v 68 := u4x3 h.g4.c890 b24 b63 (neg2 b67)
  have b88 : ¬ v 88 := u3x0 h.g7.c1407 (neg2 b67) b24
  have b12 : v 12 := u3x1 (d1870 v h) b68 b8
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b45 : ¬ v 45 := u4x2 h.g1.c245 (neg2 b6) (neg2 b12) (neg2 b48)
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b52 : v 52 := u7x0 (d2089 v h) b63 (neg2 b49) (neg2 b46) (neg2 b91) (neg2 b89) b78
  have b53 : ¬ v 53 := u4x3 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b52)
  have b55 : ¬ v 55 := u4x3 h.g1.c266 (neg2 b6) (neg2 b12) (neg2 b52)
  have b54 : v 54 := u4x1 h.g7.c1342 b53 b55 b68
  have b31 : v 31 := u7x0 (d3402 v h) (neg2 b46) (neg2 b89) (neg2 b91) (neg2 b49) b69 b63
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  have b32 : ¬ v 32 := u4x3 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31)
  have b33 : ¬ v 33 := u4x1 h.g2.c517 (neg2 b31) (neg2 b52) (neg2 b54)
  have b70 : v 70 := u4x2 (d2290 v h) b30 b33 b59
  exact u3x3 h.g8.c1433 (neg2 b91) (neg2 b70) b32

theorem d3404 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 54 ∨ ¬ v 47 ∨ ¬ v 88 ∨ ¬ v 66 ∨ v 63 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b31 : ¬ v 31 := u8x1 (d3351 v h) (neg2 b54) (neg2 b47) (neg2 b88) (neg2 b33) b78 b63 (neg2 b48)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  exact u5x5 (d3350 v h) b31 b34 (neg2 b88) b69 b63

theorem d3405 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 49 ∨ v 59 ∨ v 24 ∨ ¬ v 66 ∨ v 8 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b89 : ¬ v 89 := u3x0 h.g7.c1415 (neg2 b68) b24
  have b67 : ¬ v 67 := u4x2 h.g5.c899 b24 (neg2 b66) (neg2 b68)
  have b27 : v 27 := u4x2 h.g4.c893 b24 b63 (neg2 b68)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b47 : v 47 := u5x0 (d3349 v h) b67 b59 b49 (neg2 b7)
  have b54 : v 54 := u8x1 (d3195 v h) b61 b67 b59 (neg2 b5) b89 (neg2 b66) (neg2 b7)
  have b33 : ¬ v 33 := u7x0 (d3404 v h) (neg2 b54) (neg2 b47) (neg2 b88) (neg2 b66) b63 (neg2 b48)
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b34 : ¬ v 34 := u4x3 h.g1.c388 (neg2 b23) (neg2 b27) (neg2 b30)
  exact u5x5 (d3350 v h) b31 b34 (neg2 b88) b69 b63

theorem d3406 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 66 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x1 (d1808 v h) (neg2 b22) (neg2 b6)
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b49 : ¬ v 49 := u8x0 (d3403 v h) b59 (neg2 b66) (neg2 b6) (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b92 : ¬ v 92 := u10x0 (d3405 v h) b49 b59 b24 (neg2 b66) b8 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b68 : ¬ v 68 := u4x3 h.g4.c890 b24 b63 (neg2 b67)
  have b88 : ¬ v 88 := u3x0 h.g7.c1407 (neg2 b67) b24
  have b12 : v 12 := u3x1 (d1870 v h) b68 b8
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b43 : ¬ v 43 := u3x1 (d1829 v h) (neg2 b48) (neg2 b12)
  have b45 : ¬ v 45 := u4x2 h.g1.c245 (neg2 b6) (neg2 b12) (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  exact u5x5 (d2007 v h) b45 b75 b49 (neg2 b89) b63

theorem d3407 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 31 ∨ ¬ v 33 ∨ ¬ v 88 ∨ v 61 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b38 : v 38 := u3x2 h.g7.c1409 (neg2 b88) (neg2 b73)
  have b37 : ¬ v 37 := u3x0 (d1784 v h) (neg2 b38) (neg2 b5)
  have b40 : ¬ v 40 := u4x3 h.g2.c475 (neg2 b31) (neg2 b33) (neg2 b38)
  exact u4x4 h.g5.c1069 b37 b40 (neg2 b73) b61

theorem d3408 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ ¬ v 46 ∨ v 67 ∨ ¬ v 92 ∨ ¬ v 14 ∨ v 72 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b39 : v 39 := u5x0 (d2929 v h) b73 (neg2 b92) (neg2 b14) b67
  have b38 : ¬ v 38 := u4x2 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b39)
  have b41 : ¬ v 41 := u4x1 h.g3.c542 (neg2 b39) (neg2 b46) (neg2 b48)
  exact u4x4 h.g5.c1082 b38 b63 b41 (neg2 b74)

theorem d3409 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 46 ∨ ¬ v 88 ∨ ¬ v 92 ∨ v 69 ∨ v 63 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b34 : v 34 := u5x1 (d3350 v h) b31 (neg2 b88) b69 b63
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b32 : ¬ v 32 := u4x0 h.g2.c500 (neg2 b34) (neg2 b46) (neg2 b48)
  exact u3x3 h.g8.c1441 (neg2 b92) (neg2 b71) b32

theorem d3410 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 88 ∨ v 67 ∨ ¬ v 92 ∨ ¬ v 14 ∨ v 69 ∨ v 72 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b73 : v 73 := u10x0 (d3408 v h) (neg2 b46) b67 (neg2 b92) (neg2 b14) b72 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b38 : v 38 := u3x2 h.g7.c1409 (neg2 b88) (neg2 b73)
  have b39 : ¬ v 39 := u4x3 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b38)
  have b42 : ¬ v 42 := u4x3 h.g0.c225 (neg2 b6) (neg2 b14) (neg2 b38)
  have b31 : v 31 := u7x0 (d3409 v h) (neg2 b46) (neg2 b88) (neg2 b92) b69 b63 (neg2 b48)
  have b33 : ¬ v 33 := u6x4 (d2969 v h) b42 (neg2 b73) b39 (neg2 b31) b63
  have b35 : ¬ v 35 := u4x3 h.g0.c204 (neg2 b6) (neg2 b14) (neg2 b31)
  have b32 : ¬ v 32 := u4x3 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31)
  exact u4x4 h.g5.c1014 b32 b33 b67 b35

theorem d3411 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b6 : v 6 := u5x0 (d3355 v h) (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b66 : v 66 := u5x0 (d3400 v h) (neg2 b5) b63 (neg2 b7) (neg2 b60)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x1 (d1808 v h) (neg2 b22) (neg2 b6)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b59 : v 59 := u7x0 (d3406 v h) (neg2 b66) (neg2 b6) (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b61 : ¬ v 61 := u3x1 (d1868 v h) (neg2 b59) b8
  have b91 : ¬ v 91 := u3x0 h.g8.c1431 (neg2 b59) b8
  have b68 : v 68 := u3x1 (d1867 v h) (neg2 b59) b8
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b89 : ¬ v 89 := u3x0 h.g7.c1415 (neg2 b68) b24
  have b67 : ¬ v 67 := u4x2 h.g5.c899 b24 (neg2 b66) (neg2 b68)
  have b27 : v 27 := u4x2 h.g4.c893 b24 b63 (neg2 b68)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b43 : ¬ v 43 := u4x2 h.g2.c425 (neg2 b22) (neg2 b27) (neg2 b48)
  have b44 : ¬ v 44 := u4x2 h.g2.c430 (neg2 b23) (neg2 b27) (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b46 : ¬ v 46 := u12x0 (d3410 v h) (neg2 b88) b67 (neg2 b92) (neg2 b14) b69 b72 (neg2 b6) (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b45 : v 45 := u3x2 h.g7.c1410 (neg2 b88) (neg2 b76)
  have b47 : v 47 := u4x1 h.g6.c1177 b44 (neg2 b76) b61
  have b73 : ¬ v 73 := u6x0 (d2928 v h) b61 (neg2 b88) (neg2 b45) (neg2 b47) (neg2 b5)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b39 : v 39 := u5x0 (d2929 v h) b73 (neg2 b92) (neg2 b14) b67
  have b38 : ¬ v 38 := u4x2 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b39)
  have b41 : v 41 := u4x2 h.g5.c1082 b38 b63 (neg2 b74)
  have b32 : ¬ v 32 := u8x0 (d2280 v h) (neg2 b41) (neg2 b39) (neg2 b5) (neg2 b7) (neg2 b88) b69 b63
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b35 : ¬ v 35 := u5x0 (d1622 v h) b71 (neg2 b6) (neg2 b14) (neg2 b88)
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b33 : v 33 := u4x1 h.g5.c1017 b32 (neg2 b70) b35
  exact u4x4 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b45) (neg2 b47)

theorem d3412 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 32 ∨ ¬ v 92 ∨ ¬ v 33 ∨ v 6 ∨ v 66 ∨ ¬ v 13 ∨ v 5 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b43 : ¬ v 43 := u4x0 (d3267 v h) (neg2 b49) b6 (neg2 b48)
  have b11 : ¬ v 11 := u4x0 h.g0.c126 (neg2 b13) (neg2 b48) (neg2 b49)
  have b47 : v 47 := u7x3 (d2404 v h) b5 b43 (neg2 b49) b11 (neg2 b7) (neg2 b92)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  exact u4x4 h.g5.c1002 b32 b66 b34 b35

theorem d3413 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 18 ∨ v 61 ∨ v 59 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b19 : v 19 := u4x1 h.g4.c796 b16 b59 b61
  have b44 : ¬ v 44 := u3x0 (d1791 v h) (neg2 b7) (neg2 b46)
  have b47 : ¬ v 47 := u4x3 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b46)
  exact u4x4 h.g6.c1174 b44 b47 b59 b61

theorem d3414 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 33 ∨ v 8 ∨ v 61 ∨ v 6 ∨ v 59 ∨ v 66 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 62 ∨ v 5 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b39 : ¬ v 39 := u6x0 (d3097 v h) b59 (neg2 b18) (neg2 b65) (neg2 b7) b61
  have b32 : ¬ v 32 := u6x1 (d2861 v h) (neg2 b18) (neg2 b65) b59 (neg2 b33) (neg2 b7)
  have b49 : ¬ v 49 := u10x0 (d3412 v h) b32 (neg2 b92) (neg2 b33) b6 b66 (neg2 b13) b5 (neg2 b7) (neg2 b48)
  have b46 : ¬ v 46 := u5x0 (d3413 v h) (neg2 b18) b61 b59 (neg2 b7)
  have b12 : ¬ v 12 := u5x3 (d1587 v h) b46 b66 b49 (neg2 b92)
  have b75 : v 75 := u5x1 (d3320 v h) b46 (neg2 b92) b49 b66
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b35 : ¬ v 35 := u8x3 (d2988 v h) b72 b39 (neg2 b14) b66 (neg2 b33) (neg2 b92) b62
  exact u5x5 (d3041 v h) b32 b35 b69 b66 (neg2 b92)

theorem d3415 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 91 ∨ ¬ v 33 ∨ v 6 ∨ v 59 ∨ ¬ v 89 ∨ ¬ v 13 ∨ v 62 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b43 : ¬ v 43 := u4x0 (d3267 v h) (neg2 b49) b6 (neg2 b48)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b47 : v 47 := u4x1 h.g6.c1174 b44 b59 b61
  have b31 : ¬ v 31 := u10x7 (d2764 v h) (neg2 b13) (neg2 b89) b62 b59 (neg2 b91) (neg2 b48) (neg2 b7) (neg2 b49) b75
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b69 : v 69 := u7x0 (d3006 v h) b31 (neg2 b91) (neg2 b89) (neg2 b13) b63 (neg2 b7)
  exact u4x4 h.g5.c984 b31 (neg2 b69) b34 b35

theorem d3416 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 45 ∨ ¬ v 91 ∨ v 61 ∨ v 59 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 65 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b32 : ¬ v 32 := u3x1 (d1779 v h) (neg2 b7) (neg2 b30)
  have b39 : v 39 := u7x0 (d2463 v h) (neg2 b45) (neg2 b48) b72 b66 (neg2 b89) (neg2 b91)
  have b64 : v 64 := u6x0 (d1709 v h) (neg2 b91) b32 b63 (neg2 b69) (neg2 b29)
  have b18 : ¬ v 18 := u6x2 (d3097 v h) (neg2 b39) b59 (neg2 b65) (neg2 b7) b61
  exact u3x3 h.g8.c1432 (neg2 b91) (neg2 b64) b18

theorem d3417 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ v 49 ∨ ¬ v 91 ∨ ¬ v 33 ∨ v 61 ∨ v 59 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b69 : ¬ v 69 := u11x0 (d3416 v h) (neg2 b45) (neg2 b91) b61 b59 b66 (neg2 b89) (neg2 b65) b63 (neg2 b7) (neg2 b48)
  have b31 : v 31 := u7x1 (d3006 v h) b69 (neg2 b91) (neg2 b89) (neg2 b13) b63 (neg2 b7)
  have b47 : ¬ v 47 := u4x3 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b45)
  have b34 : ¬ v 34 := u4x1 h.g2.c497 (neg2 b31) (neg2 b45) (neg2 b48)
  have b24 : ¬ v 24 := u6x1 (d2123 v h) (neg2 b33) b59 (neg2 b45) b61 (neg2 b31)
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b32 : v 32 := u4x0 h.g5.c1000 b66 b34 b68
  have b39 : ¬ v 39 := u6x0 (d2922 v h) (neg2 b33) b61 (neg2 b32) b59 (neg2 b7)
  have b72 : v 72 := u7x3 (d2463 v h) b39 (neg2 b45) (neg2 b48) b66 (neg2 b89) (neg2 b91)
  have b41 : v 41 := u4x2 h.g6.c1108 b39 b66 b68
  have b37 : v 37 := u2x1 (d1882 v h) (neg2 b72)
  exact u4x4 h.g3.c535 (neg2 b37) (neg2 b41) (neg2 b44) (neg2 b48)

theorem d3418 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 8 ∨ v 6 ∨ v 59 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 62 ∨ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b92 : ¬ v 92 := u13x0 (d3414 v h) (neg2 b33) b8 b61 b6 b59 b66 (neg2 b65) (neg2 b13) b62 b5 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b49 : ¬ v 49 := u11x0 (d3415 v h) (neg2 b91) (neg2 b33) b6 b59 (neg2 b89) (neg2 b13) b62 b63 (neg2 b7) (neg2 b48)
  have b45 : ¬ v 45 := u13x0 (d3417 v h) b49 (neg2 b91) (neg2 b33) b61 b59 b66 (neg2 b89) (neg2 b65) (neg2 b13) b63 (neg2 b7) (neg2 b48)
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b26 : v 26 := u5x0 (d2497 v h) (neg2 b67) b61 b62 (neg2 b75)
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b31 : v 31 := u7x1 (d3006 v h) b69 (neg2 b91) (neg2 b89) (neg2 b13) b63 (neg2 b7)
  have b68 : v 68 := u3x0 (d1870 v h) b12 b8
  have b24 : ¬ v 24 := u4x0 h.g1.c391 (neg2 b26) (neg2 b31) (neg2 b33)
  exact u3x3 h.g7.c1415 (neg2 b89) (neg2 b68) b24

theorem d3419 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 47 ∨ v 75 ∨ v 33 ∨ v 6 ∨ v 59 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 62 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b35 : ¬ v 35 := u3x2 (d1782 v h) (neg2 b13) (neg2 b30)
  have b32 : ¬ v 32 := u3x1 (d1779 v h) (neg2 b7) (neg2 b30)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b14 : v 14 := u9x1 (d3144 v h) b6 (neg2 b13) (neg2 b7) b66 (neg2 b89) b33 (neg2 b92) b63
  have b69 : v 69 := u5x2 (d3041 v h) b32 b35 b66 (neg2 b92)
  have b39 : ¬ v 39 := u6x0 (d3097 v h) b59 (neg2 b18) (neg2 b65) (neg2 b7) b61
  have b46 : ¬ v 46 := u5x0 (d3413 v h) (neg2 b18) b61 b59 (neg2 b7)
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b49 : v 49 := u5x3 (d3320 v h) b46 b75 (neg2 b92) b66
  exact u8x8 (d3026 v h) b39 b72 (neg2 b14) (neg2 b49) b66 (neg2 b47) (neg2 b92) b62

theorem d3420 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 91 ∨ v 75 ∨ v 61 ∨ v 59 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 62 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b46 : ¬ v 46 := u4x2 h.g0.c123 (neg2 b7) (neg2 b13) (neg2 b49)
  have b31 : ¬ v 31 := u10x7 (d2764 v h) (neg2 b13) (neg2 b89) b62 b59 (neg2 b91) (neg2 b48) (neg2 b7) (neg2 b49) b75
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b69 : v 69 := u7x0 (d3006 v h) b31 (neg2 b91) (neg2 b89) (neg2 b13) b63 (neg2 b7)
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b45 : ¬ v 45 := u11x1 (d3416 v h) (neg2 b69) (neg2 b91) b61 b59 b66 (neg2 b89) (neg2 b65) b63 (neg2 b7) (neg2 b48)
  exact u3x3 h.g7.c1418 (neg2 b89) (neg2 b77) b45

theorem d3421 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 6 ∨ v 59 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 62 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b32 : ¬ v 32 := u3x1 (d1779 v h) (neg2 b7) (neg2 b30)
  have b35 : ¬ v 35 := u3x2 (d1782 v h) (neg2 b13) (neg2 b30)
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  have b44 : ¬ v 44 := u4x2 h.g2.c493 (neg2 b30) (neg2 b34) (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b47 : v 47 := u4x1 h.g6.c1174 b44 b59 b61
  have b92 : ¬ v 92 := u13x0 (d3419 v h) (neg2 b47) b75 b33 b6 b59 b66 (neg2 b89) (neg2 b65) (neg2 b13) b62 b63 (neg2 b7)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b49 : ¬ v 49 := u13x0 (d3420 v h) (neg2 b91) b75 b61 b59 b66 (neg2 b89) (neg2 b65) (neg2 b13) b62 b63 (neg2 b7) (neg2 b48)
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  have b69 : ¬ v 69 := u11x0 (d3416 v h) (neg2 b45) (neg2 b91) b61 b59 b66 (neg2 b89) (neg2 b65) b63 (neg2 b7) (neg2 b48)
  have b31 : ¬ v 31 := u4x0 h.g2.c497 (neg2 b34) (neg2 b45) (neg2 b48)
  exact u7x7 (d3006 v h) b69 b31 (neg2 b91) (neg2 b89) (neg2 b13) b63 (neg2 b7)

theorem d3422 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 32 ∨ ¬ v 12 ∨ ¬ v 8 ∨ ¬ v 33 ∨ v 6 ∨ v 66 ∨ ¬ v 13 ∨ v 5 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b49 : v 49 := u6x1 (d2452 v h) (neg2 b12) (neg2 b48) (neg2 b92) b66 (neg2 b8)
  exact u10x10 (d3412 v h) (neg2 b49) b32 (neg2 b92) (neg2 b33) b6 b66 (neg2 b13) b5 (neg2 b7) (neg2 b48)

theorem d3423 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 59 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 62 ∨ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b33 : v 33 := u11x0 (d3421 v h) b6 b59 b66 (neg2 b89) (neg2 b65) (neg2 b13) b62 b63 (neg2 b7) (neg2 b48)
  have b8 : v 8 := u13x1 (d3418 v h) (neg2 b33) b6 b59 b66 (neg2 b89) (neg2 b65) (neg2 b13) b62 b5 b63 (neg2 b7) (neg2 b48)
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8)
  have b12 : v 12 := u4x2 h.g4.c705 b6 b63 b14
  have b64 : v 64 := u3x1 (d1857 v h) b14 b6
  have b43 : ¬ v 43 := u3x1 (d1829 v h) (neg2 b48) (neg2 b12)
  have b18 : v 18 := u4x0 (d1911 v h) b90 (neg2 b64) (neg2 b65)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b32 : ¬ v 32 := u6x1 (d2861 v h) (neg2 b18) (neg2 b65) b59 (neg2 b33) (neg2 b7)
  have b92 : ¬ v 92 := u11x0 (d3422 v h) b32 (neg2 b12) (neg2 b8) (neg2 b33) b6 b66 (neg2 b13) b5 (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b49 : ¬ v 49 := u11x0 (d3415 v h) (neg2 b91) (neg2 b33) b6 b59 (neg2 b89) (neg2 b13) b62 b63 (neg2 b7) (neg2 b48)
  have b45 : ¬ v 45 := u13x0 (d3417 v h) b49 (neg2 b91) (neg2 b33) b61 b59 b66 (neg2 b89) (neg2 b65) (neg2 b13) b63 (neg2 b7) (neg2 b48)
  exact u5x5 (d2007 v h) b45 b75 b49 (neg2 b89) b63

theorem d3424 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 49 ∨ v 32 ∨ ¬ v 33 ∨ v 66 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  exact u4x4 h.g5.c1002 b32 b66 b34 b35

theorem d3425 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 92 ∨ ¬ v 33 ∨ v 59 ∨ v 66 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : ¬ v 5 := u4x0 (d3411 v h) b63 (neg2 b7) (neg2 b60)
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b32 : ¬ v 32 := u6x1 (d2861 v h) (neg2 b18) (neg2 b65) b59 (neg2 b33) (neg2 b7)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1841 v h) b5 (neg2 b60)
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b6 : v 6 := u11x0 (d3423 v h) b59 b66 (neg2 b89) (neg2 b65) (neg2 b13) b62 b5 b63 (neg2 b7) (neg2 b48)
  have b11 : ¬ v 11 := u4x0 h.g0.c126 (neg2 b13) (neg2 b48) (neg2 b49)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b47 : ¬ v 47 := u6x0 (d3424 v h) (neg2 b49) b32 (neg2 b33) b66 (neg2 b48)
  have b61 : v 61 := u4x3 h.g6.c1174 b44 b47 b59
  have b43 : v 43 := u7x1 (d2404 v h) b5 (neg2 b49) b47 b11 (neg2 b7) (neg2 b92)
  have b8 : v 8 := u3x2 h.g8.c1439 (neg2 b92) (neg2 b61)
  have b74 : ¬ v 74 := u5x0 (d1946 v h) (neg2 b92) (neg2 b89) (neg2 b8) (neg2 b6)
  have b35 : v 35 := u16x0 (d3124 v h) (neg2 b43) (neg2 b60) b47 b75 (neg2 b49) (neg2 b7) (neg2 b6) (neg2 b89) (neg2 b65) b66 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8)
  have b72 : v 72 := u12x0 (d3125 v h) (neg2 b35) (neg2 b43) (neg2 b49) b74 (neg2 b6) b66 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8)
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b42 : ¬ v 42 := u4x1 h.g3.c531 (neg2 b36) (neg2 b43) (neg2 b49)
  have b41 : ¬ v 41 := u4x1 h.g3.c530 (neg2 b36) (neg2 b43) (neg2 b48)
  exact u6x6 (d1725 v h) b42 b41 (neg2 b8) (neg2 b6) b63 b66

theorem d3426 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 49 ∨ ¬ v 92 ∨ ¬ v 33 ∨ v 59 ∨ v 66 ∨ ¬ v 65 ∨ v 62 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b32 : ¬ v 32 := u6x1 (d2861 v h) (neg2 b18) (neg2 b65) b59 (neg2 b33) (neg2 b7)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b39 : ¬ v 39 := u6x0 (d3097 v h) b59 (neg2 b18) (neg2 b65) (neg2 b7) b61
  have b46 : ¬ v 46 := u5x0 (d3413 v h) (neg2 b18) b61 b59 (neg2 b7)
  have b12 : ¬ v 12 := u5x3 (d1587 v h) b46 b66 b49 (neg2 b92)
  have b75 : v 75 := u5x1 (d3320 v h) b46 (neg2 b92) b49 b66
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b35 : ¬ v 35 := u8x3 (d2988 v h) b72 b39 (neg2 b14) b66 (neg2 b33) (neg2 b92) b62
  exact u5x5 (d3041 v h) b32 b35 b69 b66 (neg2 b92)

theorem d3427 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 33 ∨ v 59 ∨ v 66 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b5 : ¬ v 5 := u4x0 (d3411 v h) b63 (neg2 b7) (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1841 v h) b5 (neg2 b60)
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b6 : v 6 := u11x0 (d3423 v h) b59 b66 (neg2 b89) (neg2 b65) (neg2 b13) b62 b5 b63 (neg2 b7) (neg2 b48)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b32 : ¬ v 32 := u6x1 (d2861 v h) (neg2 b18) (neg2 b65) b59 (neg2 b33) (neg2 b7)
  have b19 : v 19 := u4x1 h.g4.c797 b16 b59 (neg2 b65)
  have b49 : ¬ v 49 := u8x0 (d3425 v h) (neg2 b92) (neg2 b33) b59 b66 b63 (neg2 b7) (neg2 b60)
  have b8 : v 8 := u9x0 (d3426 v h) b49 (neg2 b92) (neg2 b33) b59 b66 (neg2 b65) b62 (neg2 b7)
  have b74 : ¬ v 74 := u5x0 (d1946 v h) (neg2 b92) (neg2 b89) (neg2 b8) (neg2 b6)
  have b45 : ¬ v 45 := u6x2 (d2450 v h) (neg2 b6) b49 (neg2 b92) b66 (neg2 b8)
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b35 : v 35 := u5x1 (d3041 v h) b32 b69 b66 (neg2 b92)
  have b42 : v 42 := u8x0 (d3122 v h) (neg2 b73) b72 (neg2 b6) b66 (neg2 b92) b63 (neg2 b8)
  have b54 : ¬ v 54 := u8x0 (d2852 v h) (neg2 b19) b78 (neg2 b35) b66 (neg2 b18) (neg2 b92) (neg2 b33)
  have b40 : ¬ v 40 := u4x2 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b42)
  have b53 : ¬ v 53 := u6x4 (d2460 v h) b54 (neg2 b7) (neg2 b60) b62 (neg2 b8)
  have b36 : v 36 := u4x0 h.g5.c1042 b40 (neg2 b73) b62
  have b56 : v 56 := u5x1 (d2415 v h) b53 b78 b66 (neg2 b92)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b50 : ¬ v 50 := u4x2 h.g3.c552 (neg2 b36) (neg2 b42) (neg2 b56)
  exact u4x4 (d1595 v h) b50 b62 b80 b54

theorem d3428 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 91 ∨ ¬ v 33 ∨ v 59 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 13 ∨ v 62 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b46 : ¬ v 46 := u4x2 h.g0.c123 (neg2 b7) (neg2 b13) (neg2 b49)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b31 : ¬ v 31 := u10x7 (d2764 v h) (neg2 b13) (neg2 b89) b62 b59 (neg2 b91) (neg2 b48) (neg2 b7) (neg2 b49) b75
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b69 : v 69 := u7x0 (d3006 v h) b31 (neg2 b91) (neg2 b89) (neg2 b13) b63 (neg2 b7)
  have b47 : v 47 := u4x1 h.g6.c1175 b44 b59 (neg2 b77)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b32 : v 32 := u6x2 (d3424 v h) (neg2 b47) (neg2 b49) (neg2 b33) b66 (neg2 b48)
  exact u3x3 (d1779 v h) (neg2 b7) (neg2 b32) (neg2 b30)

theorem d3429 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ v 8 ∨ v 49 ∨ ¬ v 91 ∨ ¬ v 33 ∨ ¬ v 6 ∨ v 59 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b12 : ¬ v 12 := u4x1 h.g1.c245 (neg2 b6) (neg2 b45) (neg2 b48)
  have b61 : v 61 := u13x4 (d3417 v h) (neg2 b45) b49 (neg2 b91) (neg2 b33) b59 b66 (neg2 b89) (neg2 b65) (neg2 b13) b63 (neg2 b7) (neg2 b48)
  exact u3x3 (d1871 v h) (neg2 b61) b12 b8

theorem d3430 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 49 ∨ ¬ v 91 ∨ ¬ v 33 ∨ ¬ v 6 ∨ v 59 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b45 : ¬ v 45 := u14x0 (d3429 v h) b8 b49 (neg2 b91) (neg2 b33) (neg2 b6) b59 b66 (neg2 b89) (neg2 b65) (neg2 b13) b63 (neg2 b7) (neg2 b48)
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b31 : v 31 := u7x1 (d3006 v h) b69 (neg2 b91) (neg2 b89) (neg2 b13) b63 (neg2 b7)
  have b68 : v 68 := u3x0 (d1870 v h) b12 b8
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  exact u4x4 h.g1.c391 (neg2 b24) (neg2 b26) (neg2 b31) (neg2 b33)

theorem d3431 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ v 32 ∨ ¬ v 91 ∨ v 59 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b71 : ¬ v 71 := u6x0 (d3286 v h) (neg2 b45) (neg2 b89) b32 b66 (neg2 b48)
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b64 : v 64 := u6x0 (d1709 v h) (neg2 b91) b32 b63 (neg2 b69) (neg2 b29)
  have b19 : v 19 := u5x1 (d2216 v h) (neg2 b65) (neg2 b64) (neg2 b30) (neg2 b29)
  have b39 : v 39 := u7x0 (d2463 v h) (neg2 b45) (neg2 b48) b72 b66 (neg2 b89) (neg2 b91)
  have b18 : v 18 := u4x0 (d1911 v h) b90 (neg2 b64) (neg2 b65)
  have b37 : ¬ v 37 := u3x0 (d1785 v h) (neg2 b39) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b7) (neg2 b13) (neg2 b39)
  have b40 : ¬ v 40 := u4x3 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39)
  exact u4x4 h.g5.c1068 b37 b40 b59 b42

theorem d3432 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 59 ∨ v 66 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b5 : ¬ v 5 := u4x0 (d3411 v h) b63 (neg2 b7) (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1841 v h) b5 (neg2 b60)
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b6 : v 6 := u11x0 (d3423 v h) b59 b66 (neg2 b89) (neg2 b65) (neg2 b13) b62 b5 b63 (neg2 b7) (neg2 b48)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b92 : ¬ v 92 := u7x0 (d3427 v h) (neg2 b33) b59 b66 b63 (neg2 b7) (neg2 b60)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b49 : ¬ v 49 := u11x0 (d3428 v h) (neg2 b91) (neg2 b33) b59 b66 (neg2 b89) (neg2 b13) b62 b63 (neg2 b7) (neg2 b48)
  have b8 : v 8 := u13x0 (d3430 v h) b49 (neg2 b91) (neg2 b33) (neg2 b6) b59 b66 (neg2 b89) (neg2 b65) (neg2 b13) b63 (neg2 b7) (neg2 b48)
  have b32 : ¬ v 32 := u7x0 (d3146 v h) (neg2 b6) (neg2 b13) (neg2 b7) (neg2 b89) b63 (neg2 b8)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b45 : ¬ v 45 := u11x0 (d3431 v h) b32 (neg2 b91) b59 b66 (neg2 b89) (neg2 b65) (neg2 b13) b63 (neg2 b7) (neg2 b48)
  have b64 : v 64 := u4x2 h.g6.c1185 b45 b63 b49
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b53 : ¬ v 53 := u7x2 (d2459 v h) (neg2 b64) b62 (neg2 b91) (neg2 b65) b90 (neg2 b8)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b79 : ¬ v 79 := u3x1 h.g8.c1436 (neg2 b91) b53
  have b31 : v 31 := u7x1 (d3006 v h) b69 (neg2 b91) (neg2 b89) (neg2 b13) b63 (neg2 b7)
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b34 : v 34 := u4x2 h.g5.c1001 b32 b66 (neg2 b71)
  have b52 : v 52 := u3x2 h.g7.c1419 (neg2 b89) (neg2 b80)
  have b55 : v 55 := u4x2 h.g7.c1325 b53 b66 (neg2 b80)
  exact u4x4 h.g2.c518 (neg2 b31) (neg2 b34) (neg2 b52) (neg2 b55)

theorem d3433 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 49 ∨ ¬ v 92 ∨ v 33 ∨ v 59 ∨ v 66 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 62 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b39 : ¬ v 39 := u6x0 (d3097 v h) b59 (neg2 b18) (neg2 b65) (neg2 b7) b61
  have b47 : v 47 := u4x1 h.g6.c1174 b44 b59 b61
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b32 : ¬ v 32 := u3x1 (d1779 v h) (neg2 b7) (neg2 b30)
  have b35 : ¬ v 35 := u3x2 (d1782 v h) (neg2 b13) (neg2 b30)
  have b12 : ¬ v 12 := u5x2 (d3082 v h) b35 b32 b66 (neg2 b92)
  have b69 : v 69 := u5x2 (d3041 v h) b32 b35 b66 (neg2 b92)
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  exact u8x8 (d3026 v h) b39 b72 (neg2 b14) (neg2 b49) b66 (neg2 b47) (neg2 b92) b62

theorem d3434 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 49 ∨ ¬ v 92 ∨ v 59 ∨ v 66 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : ¬ v 5 := u4x0 (d3411 v h) b63 (neg2 b7) (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1841 v h) b5 (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b33 : ¬ v 33 := u6x0 (d3432 v h) b59 b66 b63 (neg2 b7) (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b6 : v 6 := u11x0 (d3423 v h) b59 b66 (neg2 b89) (neg2 b65) (neg2 b13) b62 b5 b63 (neg2 b7) (neg2 b48)
  have b8 : v 8 := u10x0 (d3433 v h) (neg2 b49) (neg2 b92) b33 b59 b66 (neg2 b65) (neg2 b13) b62 (neg2 b7)
  have b32 : ¬ v 32 := u6x0 (d3159 v h) (neg2 b6) b62 (neg2 b89) b33 (neg2 b8)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b11 : ¬ v 11 := u4x0 h.g0.c126 (neg2 b13) (neg2 b48) (neg2 b49)
  have b47 : ¬ v 47 := u11x2 (d3127 v h) b32 b35 (neg2 b49) (neg2 b6) (neg2 b89) b66 b62 (neg2 b92) b63 (neg2 b8)
  have b43 : ¬ v 43 := u16x1 (d3149 v h) b35 b47 b32 (neg2 b6) b75 (neg2 b49) (neg2 b7) b66 b62 (neg2 b89) b33 (neg2 b92) b63 (neg2 b8) (neg2 b60)
  exact u7x7 (d2404 v h) b5 b43 (neg2 b49) b47 b11 (neg2 b7) (neg2 b92)

theorem d3435 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 92 ∨ v 59 ∨ v 66 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u4x0 (d3411 v h) b63 (neg2 b7) (neg2 b60)
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b19 : v 19 := u4x1 h.g4.c797 b16 b59 (neg2 b65)
  have b33 : ¬ v 33 := u6x0 (d3432 v h) b59 b66 b63 (neg2 b7) (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1841 v h) b5 (neg2 b60)
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b6 : v 6 := u11x0 (d3423 v h) b59 b66 (neg2 b89) (neg2 b65) (neg2 b13) b62 b5 b63 (neg2 b7) (neg2 b48)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b8 : v 8 := u10x0 (d3433 v h) (neg2 b49) (neg2 b92) b33 b59 b66 (neg2 b65) (neg2 b13) b62 (neg2 b7)
  have b35 : v 35 := u8x0 (d3434 v h) (neg2 b49) (neg2 b92) b59 b66 b63 (neg2 b7) (neg2 b60)
  have b34 : ¬ v 34 := u4x0 h.g2.c504 (neg2 b35) (neg2 b48) (neg2 b49)
  have b29 : v 29 := u4x0 h.g5.c937 b33 b34 b62
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b47 : v 47 := u6x0 (d1703 v h) b62 b59 b44 (neg2 b35) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b79 : ¬ v 79 := u7x0 (d2159 v h) b62 (neg2 b49) (neg2 b18) (neg2 b19) (neg2 b47) (neg2 b29)
  have b52 : v 52 := u7x0 (d2096 v h) (neg2 b49) b63 (neg2 b47) b62 (neg2 b89) b50
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b53 : ¬ v 53 := u4x3 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b52)
  exact u3x3 h.g8.c1444 (neg2 b92) (neg2 b80) b53

theorem d3436 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 49 ∨ ¬ v 18 ∨ ¬ v 92 ∨ v 33 ∨ v 59 ∨ v 66 ∨ ¬ v 13 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b46 : ¬ v 46 := u5x0 (d3413 v h) (neg2 b18) b61 b59 (neg2 b7)
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b75 : v 75 := u5x1 (d3320 v h) b46 (neg2 b92) b49 b66
  have b32 : ¬ v 32 := u3x1 (d1779 v h) (neg2 b7) (neg2 b30)
  have b35 : ¬ v 35 := u3x2 (d1782 v h) (neg2 b13) (neg2 b30)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  exact u5x5 (d3041 v h) b32 b35 b69 b66 (neg2 b92)

theorem d3437 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 59 ∨ v 66 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : ¬ v 33 := u6x0 (d3432 v h) b59 b66 b63 (neg2 b7) (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b5 : ¬ v 5 := u4x0 (d3411 v h) b63 (neg2 b7) (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1841 v h) b5 (neg2 b60)
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b6 : v 6 := u11x0 (d3423 v h) b59 b66 (neg2 b89) (neg2 b65) (neg2 b13) b62 b5 b63 (neg2 b7) (neg2 b48)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  have b49 : ¬ v 49 := u7x0 (d3435 v h) (neg2 b92) b59 b66 b63 (neg2 b7) (neg2 b60)
  have b61 : v 61 := u9x0 (d3436 v h) b49 (neg2 b18) (neg2 b92) b33 b59 b66 (neg2 b13) (neg2 b7)
  have b8 : v 8 := u3x2 h.g8.c1439 (neg2 b92) (neg2 b61)
  have b32 : ¬ v 32 := u6x0 (d3159 v h) (neg2 b6) b62 (neg2 b89) b33 (neg2 b8)
  have b74 : ¬ v 74 := u5x0 (d1946 v h) (neg2 b92) (neg2 b89) (neg2 b8) (neg2 b6)
  have b45 : ¬ v 45 := u6x2 (d2450 v h) (neg2 b6) b49 (neg2 b92) b66 (neg2 b8)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b46 : ¬ v 46 := u3x1 (d1827 v h) (neg2 b43) (neg2 b8)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b35 : v 35 := u5x1 (d3041 v h) b32 b69 b66 (neg2 b92)
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b67 : v 67 := u4x2 h.g6.c1212 b46 b66 b49
  have b42 : v 42 := u8x0 (d3122 v h) (neg2 b73) b72 (neg2 b6) b66 (neg2 b92) b63 (neg2 b8)
  have b29 : v 29 := u4x0 h.g5.c934 b33 (neg2 b70) b62
  have b26 : v 26 := u4x1 h.g4.c854 b22 (neg2 b67) (neg2 b68)
  have b36 : ¬ v 36 := u4x2 h.g2.c468 (neg2 b29) (neg2 b35) (neg2 b42)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b40 : v 40 := u4x1 h.g5.c1042 b36 (neg2 b73) b62
  have b54 : ¬ v 54 := u8x0 (d3148 v h) (neg2 b40) (neg2 b42) b78 (neg2 b26) (neg2 b24) (neg2 b89) b63
  have b53 : ¬ v 53 := u6x4 (d2460 v h) b54 (neg2 b7) (neg2 b60) b62 (neg2 b8)
  have b80 : v 80 := u4x2 (d1595 v h) b50 b62 b54
  exact u3x3 h.g8.c1444 (neg2 b92) (neg2 b80) b53

theorem d3438 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 91 ∨ v 59 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 62 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b46 : ¬ v 46 := u4x2 h.g0.c123 (neg2 b7) (neg2 b13) (neg2 b49)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b31 : ¬ v 31 := u10x7 (d2764 v h) (neg2 b13) (neg2 b89) b62 b59 (neg2 b91) (neg2 b48) (neg2 b7) (neg2 b49) b75
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b69 : v 69 := u7x0 (d3006 v h) b31 (neg2 b91) (neg2 b89) (neg2 b13) b63 (neg2 b7)
  have b45 : v 45 := u3x2 h.g7.c1418 (neg2 b89) (neg2 b77)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b32 : v 32 := u11x1 (d3431 v h) (neg2 b45) (neg2 b91) b59 b66 (neg2 b89) (neg2 b65) (neg2 b13) b63 (neg2 b7) (neg2 b48)
  exact u3x3 (d1779 v h) (neg2 b7) (neg2 b32) (neg2 b30)

theorem d3439 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ v 8 ∨ ¬ v 91 ∨ v 33 ∨ ¬ v 6 ∨ v 59 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b12 : ¬ v 12 := u4x1 h.g1.c245 (neg2 b6) (neg2 b45) (neg2 b48)
  have b32 : v 32 := u11x1 (d3431 v h) (neg2 b45) (neg2 b91) b59 b66 (neg2 b89) (neg2 b65) (neg2 b13) b63 (neg2 b7) (neg2 b48)
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  have b30 : ¬ v 30 := u3x2 (d1779 v h) (neg2 b7) (neg2 b32)
  exact u4x4 h.g5.c958 b30 b33 b59 b61

theorem d3440 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 91 ∨ v 33 ∨ ¬ v 6 ∨ v 59 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 62 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b49 : ¬ v 49 := u11x0 (d3438 v h) (neg2 b91) b59 b66 (neg2 b89) (neg2 b65) (neg2 b13) b62 b63 (neg2 b7) (neg2 b48)
  have b45 : ¬ v 45 := u13x0 (d3439 v h) b8 (neg2 b91) b33 (neg2 b6) b59 b66 (neg2 b89) (neg2 b65) (neg2 b13) b63 (neg2 b7) (neg2 b48)
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b31 : v 31 := u7x1 (d3006 v h) b69 (neg2 b91) (neg2 b89) (neg2 b13) b63 (neg2 b7)
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b34 : v 34 := u4x2 h.g5.c937 b29 b33 b62
  exact u4x4 h.g2.c493 (neg2 b30) (neg2 b34) (neg2 b44) (neg2 b48)

theorem d3441 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 66 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b5 : ¬ v 5 := u4x0 (d3411 v h) b63 (neg2 b7) (neg2 b60)
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1841 v h) b5 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b6 : v 6 := u11x0 (d3423 v h) b59 b66 (neg2 b89) (neg2 b65) (neg2 b13) b62 b5 b63 (neg2 b7) (neg2 b48)
  have b33 : ¬ v 33 := u6x0 (d3432 v h) b59 b66 b63 (neg2 b7) (neg2 b60)
  have b92 : ¬ v 92 := u6x0 (d3437 v h) b59 b66 b63 (neg2 b7) (neg2 b60)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b49 : ¬ v 49 := u11x0 (d3438 v h) (neg2 b91) b59 b66 (neg2 b89) (neg2 b65) (neg2 b13) b62 b63 (neg2 b7) (neg2 b48)
  have b8 : v 8 := u13x0 (d3440 v h) (neg2 b91) b33 (neg2 b6) b59 b66 (neg2 b89) (neg2 b65) (neg2 b13) b62 b63 (neg2 b7) (neg2 b48)
  have b32 : ¬ v 32 := u6x0 (d3159 v h) (neg2 b6) b62 (neg2 b89) b33 (neg2 b8)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b45 : ¬ v 45 := u11x0 (d3431 v h) b32 (neg2 b91) b59 b66 (neg2 b89) (neg2 b65) (neg2 b13) b63 (neg2 b7) (neg2 b48)
  have b30 : v 30 := u4x0 (d2290 v h) b33 b70 b59
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b35 : ¬ v 35 := u3x2 (d1782 v h) (neg2 b13) (neg2 b30)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  exact u4x4 h.g2.c493 (neg2 b30) (neg2 b34) (neg2 b44) (neg2 b48)

theorem d3442 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 33 ∨ ¬ v 49 ∨ ¬ v 92 ∨ ¬ v 59 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 62 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b46 : ¬ v 46 := u4x2 h.g0.c123 (neg2 b7) (neg2 b13) (neg2 b49)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b47 : v 47 := u4x1 h.g6.c1177 b44 (neg2 b76) b61
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b32 : v 32 := u6x2 (d3424 v h) (neg2 b47) (neg2 b49) (neg2 b33) b66 (neg2 b48)
  have b31 : v 31 := u4x0 h.g5.c975 b63 b34 b35
  have b19 : ¬ v 19 := u4x1 h.g1.c310 (neg2 b18) (neg2 b32) (neg2 b33)
  have b78 : v 78 := u13x0 (d2981 v h) b66 (neg2 b14) (neg2 b32) (neg2 b31) b61 (neg2 b92) (neg2 b49) (neg2 b47) (neg2 b89) (neg2 b13) b63 b62
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b64 : ¬ v 64 := u4x2 h.g4.c800 b16 b19 (neg2 b65)
  have b50 : v 50 := u2x1 (d1878 v h) (neg2 b78)
  have b51 : v 51 := u2x1 (d1884 v h) (neg2 b78)
  have b56 : ¬ v 56 := u3x0 (d1836 v h) (neg2 b14) (neg2 b50)
  have b53 : ¬ v 53 := u3x2 (d1797 v h) (neg2 b51) (neg2 b7)
  have b52 : v 52 := u4x0 h.g7.c1293 b63 b64 b56
  have b67 : v 67 := u4x2 h.g7.c1320 b53 b66 b56
  have b22 : ¬ v 22 := u4x0 h.g2.c443 (neg2 b24) (neg2 b50) (neg2 b52)
  exact u4x4 h.g4.c854 b22 b26 (neg2 b67) (neg2 b68)

theorem d3443 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 49 ∨ ¬ v 92 ∨ v 66 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u4x0 (d3411 v h) b63 (neg2 b7) (neg2 b60)
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b11 : ¬ v 11 := u4x0 h.g0.c126 (neg2 b13) (neg2 b48) (neg2 b49)
  have b59 : v 59 := u5x0 (d3441 v h) b66 b63 (neg2 b7) (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1841 v h) b5 (neg2 b60)
  have b8 : v 8 := u13x0 (d3442 v h) (neg2 b33) (neg2 b49) (neg2 b92) (neg2 b59) b66 (neg2 b89) (neg2 b65) (neg2 b13) b62 b63 (neg2 b7) (neg2 b48)
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8)
  have b6 : v 6 := u3x2 (d1860 v h) b14 (neg2 b59)
  have b74 : ¬ v 74 := u5x0 (d1946 v h) (neg2 b92) (neg2 b89) (neg2 b8) (neg2 b6)
  have b47 : ¬ v 47 := u10x1 (d3132 v h) (neg2 b49) (neg2 b6) (neg2 b89) b66 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8)
  have b43 : v 43 := u7x1 (d2404 v h) b5 (neg2 b49) b47 b11 (neg2 b7) (neg2 b92)
  have b35 : v 35 := u16x0 (d3124 v h) (neg2 b43) (neg2 b60) b47 b75 (neg2 b49) (neg2 b7) (neg2 b6) (neg2 b89) (neg2 b65) b66 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8)
  have b72 : v 72 := u12x0 (d3125 v h) (neg2 b35) (neg2 b43) (neg2 b49) b74 (neg2 b6) b66 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8)
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b42 : ¬ v 42 := u4x1 h.g3.c531 (neg2 b36) (neg2 b43) (neg2 b49)
  have b41 : ¬ v 41 := u4x1 h.g3.c530 (neg2 b36) (neg2 b43) (neg2 b48)
  exact u6x6 (d1725 v h) b42 b41 (neg2 b8) (neg2 b6) b63 b66

theorem d3444 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 14 ∨ v 61 ∨ v 33 ∨ ¬ v 49 ∨ ¬ v 92 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 62 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b46 : ¬ v 46 := u4x2 h.g0.c123 (neg2 b7) (neg2 b13) (neg2 b49)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b47 : v 47 := u4x1 h.g6.c1177 b44 (neg2 b76) b61
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b30 : v 30 := u4x0 (d2979 v h) b71 b61 b33
  have b35 : ¬ v 35 := u3x2 (d1782 v h) (neg2 b13) (neg2 b30)
  have b69 : v 69 := u5x2 (d3041 v h) b32 b35 b66 (neg2 b92)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b64 : v 64 := u5x2 (d2581 v h) (neg2 b29) (neg2 b89) b63 (neg2 b14)
  have b19 : v 19 := u5x1 (d2216 v h) (neg2 b65) (neg2 b64) (neg2 b30) (neg2 b29)
  have b39 : v 39 := u8x0 (d3026 v h) b72 (neg2 b14) (neg2 b49) b66 (neg2 b47) (neg2 b92) b62
  have b52 : v 52 := u7x0 (d2096 v h) (neg2 b49) b63 (neg2 b47) b62 (neg2 b89) b50
  have b26 : v 26 := u9x2 (d3000 v h) b31 b33 b61 (neg2 b68) (neg2 b89) (neg2 b13) b63 (neg2 b7)
  have b79 : ¬ v 79 := u7x0 (d2159 v h) b62 (neg2 b49) (neg2 b18) (neg2 b19) (neg2 b47) (neg2 b29)
  have b54 : ¬ v 54 := u4x3 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b52)
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b55 : v 55 := u4x2 h.g6.c1261 b50 b54 b62
  have b53 : v 53 := u3x2 h.g8.c1444 (neg2 b92) (neg2 b80)
  exact u7x7 (d1620 v h) (neg2 b39) (neg2 b7) (neg2 b55) (neg2 b19) b61 (neg2 b53) (neg2 b18)

theorem d3445 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 34 ∨ ¬ v 32 ∨ ¬ v 14 ∨ v 61 ∨ ¬ v 49 ∨ ¬ v 92 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 13 ∨ v 62 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b46 : ¬ v 46 := u4x2 h.g0.c123 (neg2 b7) (neg2 b13) (neg2 b49)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b47 : v 47 := u4x1 h.g6.c1177 b44 (neg2 b76) b61
  have b78 : v 78 := u13x0 (d2981 v h) b66 (neg2 b14) (neg2 b32) (neg2 b31) b61 (neg2 b92) (neg2 b49) (neg2 b47) (neg2 b89) (neg2 b13) b63 b62
  have b39 : ¬ v 39 := u7x0 (d2983 v h) (neg2 b32) (neg2 b34) (neg2 b31) (neg2 b13) b63 (neg2 b7)
  have b72 : ¬ v 72 := u2x1 (d1616 v h) (neg2 b78)
  exact u8x8 (d3026 v h) b39 b72 (neg2 b14) (neg2 b49) b66 (neg2 b47) (neg2 b92) b62

theorem d3446 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 61 ∨ ¬ v 7 ∨ v 33 ∨ ¬ v 49 ∨ ¬ v 92 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 62 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b32 : v 32 := u13x0 (d3444 v h) (neg2 b14) b61 b33 (neg2 b49) (neg2 b92) b66 (neg2 b89) (neg2 b65) (neg2 b13) b62 b63 (neg2 b7)
  have b30 : ¬ v 30 := u3x2 (d1779 v h) (neg2 b7) (neg2 b32)
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b7) (neg2 b13) (neg2 b32)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b34 : v 34 := u4x2 h.g5.c964 b30 b33 b61
  have b31 : ¬ v 31 := u13x0 (d3445 v h) (neg2 b34) (neg2 b32) (neg2 b14) b61 (neg2 b49) (neg2 b92) b66 (neg2 b89) (neg2 b13) b62 b63 (neg2 b7)
  exact u5x5 (d1998 v h) b31 (neg2 b89) b35 b69 b63

theorem d3447 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 33 ∨ ¬ v 49 ∨ ¬ v 92 ∨ ¬ v 59 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 62 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  exact u12x12 (d3446 v h) (neg2 b14) b61 (neg2 b7) b33 (neg2 b49) (neg2 b92) b66 (neg2 b89) (neg2 b65) (neg2 b13) b62 b63

theorem d3449 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 49 ∨ ¬ v 92 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 13 ∨ v 62 ∨ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b32 : ¬ v 32 := u7x0 (d3146 v h) (neg2 b6) (neg2 b13) (neg2 b7) (neg2 b89) b63 (neg2 b8)
  have b11 : ¬ v 11 := u4x0 h.g0.c126 (neg2 b13) (neg2 b48) (neg2 b49)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b35 : ¬ v 35 := u3x2 (d1782 v h) (neg2 b13) (neg2 b30)
  have b34 : v 34 := u4x2 h.g5.c984 b31 (neg2 b69) b35
  have b47 : ¬ v 47 := u11x2 (d3127 v h) b32 b35 (neg2 b49) (neg2 b6) (neg2 b89) b66 b62 (neg2 b92) b63 (neg2 b8)
  have b43 : ¬ v 43 := u4x2 h.g2.c488 (neg2 b29) (neg2 b34) (neg2 b48)
  exact u7x7 (d2404 v h) b5 b43 (neg2 b49) b47 b11 (neg2 b7) (neg2 b92)

theorem d3450 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 92 ∨ v 66 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b59 : v 59 := u5x0 (d3441 v h) b66 b63 (neg2 b7) (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b5 : ¬ v 5 := u4x0 (d3411 v h) b63 (neg2 b7) (neg2 b60)
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1841 v h) b5 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b11 : ¬ v 11 := u4x0 h.g0.c126 (neg2 b13) (neg2 b48) (neg2 b49)
  have b33 : ¬ v 33 := u7x0 (d3443 v h) (neg2 b49) (neg2 b92) b66 b63 (neg2 b7) (neg2 b60)
  have b8 : v 8 := u12x0 (d3447 v h) b33 (neg2 b49) (neg2 b92) (neg2 b59) b66 (neg2 b89) (neg2 b65) (neg2 b13) b62 b63 (neg2 b7)
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8)
  have b6 : v 6 := u9x0 (d3144 v h) b14 (neg2 b13) (neg2 b7) b66 (neg2 b89) b33 (neg2 b92) b63
  have b32 : ¬ v 32 := u7x0 (d3146 v h) (neg2 b6) (neg2 b13) (neg2 b7) (neg2 b89) b63 (neg2 b8)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b69 : ¬ v 69 := u13x0 (d3449 v h) (neg2 b6) (neg2 b8) (neg2 b49) (neg2 b92) b66 (neg2 b89) (neg2 b13) b62 b5 b63 (neg2 b7) (neg2 b48)
  have b35 : v 35 := u5x1 (d3041 v h) b32 b69 b66 (neg2 b92)
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b29 : v 29 := u4x0 h.g5.c934 b33 (neg2 b70) b62
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b43 : ¬ v 43 := u4x2 h.g2.c489 (neg2 b29) (neg2 b35) (neg2 b49)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b47 : v 47 := u7x3 (d2404 v h) b5 b43 (neg2 b49) b11 (neg2 b7) (neg2 b92)
  have b52 : v 52 := u7x0 (d2096 v h) (neg2 b49) b63 (neg2 b47) b62 (neg2 b89) b50
  have b53 : ¬ v 53 := u4x3 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b52)
  have b56 : v 56 := u5x1 (d2415 v h) b53 b78 b66 (neg2 b92)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b54 : ¬ v 54 := u4x2 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b56)
  exact u4x4 (d1595 v h) b50 b62 b80 b54

theorem d3451 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 54 ∨ ¬ v 19 ∨ ¬ v 34 ∨ ¬ v 64 ∨ v 72 ∨ ¬ v 14 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 66 ∨ ¬ v 65 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b42 : v 42 := u5x1 (d2396 v h) b39 b66 b72 (neg2 b92)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b36 : ¬ v 36 := u3x0 (d1824 v h) (neg2 b42) (neg2 b14)
  have b40 : ¬ v 40 := u9x1 (d2855 v h) (neg2 b54) (neg2 b42) (neg2 b19) (neg2 b34) (neg2 b64) b66 (neg2 b65) (neg2 b33)
  exact u4x4 h.g5.c1042 b36 b40 (neg2 b73) b62

theorem d3452 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 19 ∨ ¬ v 46 ∨ ¬ v 18 ∨ ¬ v 13 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b37 : ¬ v 37 := u3x0 (d1785 v h) (neg2 b39) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b7) (neg2 b13) (neg2 b39)
  have b40 : ¬ v 40 := u4x3 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39)
  have b41 : ¬ v 41 := u4x1 h.g3.c542 (neg2 b39) (neg2 b46) (neg2 b48)
  exact u4x4 h.g5.c1074 b37 b40 b41 b42

theorem d3453 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 14 ∨ ¬ v 33 ∨ v 49 ∨ ¬ v 92 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 62 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b75 : ¬ v 75 := u2x1 (d2864 v h) (neg2 b69)
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b64 : v 64 := u5x2 (d2581 v h) (neg2 b29) (neg2 b89) b63 (neg2 b14)
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b34 : v 34 := u4x2 h.g5.c984 b31 (neg2 b69) b35
  have b19 : v 19 := u6x1 (d3037 v h) b35 b31 (neg2 b89) (neg2 b65) b63
  have b39 : ¬ v 39 := u7x0 (d3452 v h) (neg2 b19) (neg2 b46) (neg2 b18) (neg2 b13) (neg2 b7) (neg2 b48)
  have b54 : ¬ v 54 := u12x1 (d3451 v h) b39 (neg2 b19) (neg2 b34) (neg2 b64) b72 (neg2 b14) (neg2 b33) (neg2 b92) b66 (neg2 b65) b62
  have b52 : v 52 := u7x0 (d2996 v h) b54 b78 (neg2 b14) (neg2 b89) b63 b62
  have b55 : v 55 := u4x2 h.g6.c1261 b50 b54 b62
  exact u4x4 h.g3.c581 (neg2 b45) (neg2 b48) (neg2 b52) (neg2 b55)

theorem d3454 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 35 ∨ ¬ v 14 ∨ v 61 ∨ ¬ v 33 ∨ v 49 ∨ v 16 ∨ ¬ v 18 ∨ ¬ v 92 ∨ v 66 ∨ ¬ v 89 ∨ v 62 ∨ v 63 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b20 : ¬ v 20 := u4x1 h.g1.c353 (neg2 b18) (neg2 b46) (neg2 b48)
  have b72 : v 72 := u11x2 (d3033 v h) (neg2 b14) (neg2 b35) (neg2 b45) (neg2 b46) b66 (neg2 b33) (neg2 b89) b63 (neg2 b92) b62
  have b19 : v 19 := u4x1 h.g4.c802 b16 b20 b61
  have b78 : ¬ v 78 := u2x0 (d1616 v h) (neg2 b72)
  have b54 : ¬ v 54 := u8x0 (d2852 v h) (neg2 b19) b78 (neg2 b35) b66 (neg2 b18) (neg2 b92) (neg2 b33)
  have b52 : v 52 := u7x0 (d2996 v h) b54 b78 (neg2 b14) (neg2 b89) b63 b62
  have b53 : ¬ v 53 := u4x3 h.g3.c579 (neg2 b45) (neg2 b46) (neg2 b52)
  have b55 : ¬ v 55 := u4x3 h.g3.c581 (neg2 b45) (neg2 b48) (neg2 b52)
  have b56 : v 56 := u5x1 (d2415 v h) b53 b78 b66 (neg2 b92)
  have b50 : v 50 := u4x0 h.g6.c1261 b54 b55 b62
  exact u3x3 (d1836 v h) (neg2 b56) (neg2 b14) (neg2 b50)

theorem d3455 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 14 ∨ v 61 ∨ ¬ v 33 ∨ v 49 ∨ ¬ v 92 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 62 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b75 : v 75 := u14x0 (d3454 v h) (neg2 b35) (neg2 b14) b61 (neg2 b33) b49 b16 (neg2 b18) (neg2 b92) b66 (neg2 b89) b62 b63 (neg2 b48)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b64 : v 64 := u3x0 (d2560 v h) (neg2 b48) (neg2 b75)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b39 : v 39 := u8x1 (d2988 v h) b72 (neg2 b14) (neg2 b35) b66 (neg2 b33) (neg2 b92) b62
  have b54 : ¬ v 54 := u8x0 (d2852 v h) (neg2 b19) b78 (neg2 b35) b66 (neg2 b18) (neg2 b92) (neg2 b33)
  have b37 : ¬ v 37 := u3x0 (d1785 v h) (neg2 b39) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b7) (neg2 b13) (neg2 b39)
  have b40 : ¬ v 40 := u5x3 (d2557 v h) (neg2 b65) (neg2 b39) (neg2 b64) (neg2 b75)
  have b52 : v 52 := u7x0 (d2996 v h) b54 b78 (neg2 b14) (neg2 b89) b63 b62
  have b73 : ¬ v 73 := u5x1 (d2508 v h) b40 b61 b62 (neg2 b75)
  have b41 : v 41 := u4x2 h.g5.c1074 b37 b40 b42
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b38 : v 38 := u3x2 h.g7.c1417 (neg2 b89) (neg2 b74)
  have b80 : ¬ v 80 := u5x0 (d3060 v h) (neg2 b38) (neg2 b39) (neg2 b89) (neg2 b92)
  have b55 : ¬ v 55 := u4x3 h.g3.c560 (neg2 b38) (neg2 b41) (neg2 b52)
  have b50 : v 50 := u4x0 (d1595 v h) b62 b80 b54
  have b51 : v 51 := u4x0 h.g7.c1288 b54 b55 b61
  exact u4x4 h.g3.c568 (neg2 b43) (neg2 b44) (neg2 b50) (neg2 b51)

theorem d3456 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 33 ∨ v 49 ∨ ¬ v 92 ∨ ¬ v 59 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 62 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b69 : ¬ v 69 := u13x0 (d3453 v h) (neg2 b14) (neg2 b33) b49 (neg2 b92) b66 (neg2 b89) (neg2 b65) (neg2 b13) b62 b63 (neg2 b7) (neg2 b48)
  have b35 : ¬ v 35 := u14x0 (d3455 v h) (neg2 b14) b61 (neg2 b33) b49 (neg2 b92) b66 (neg2 b89) (neg2 b65) (neg2 b13) b62 b63 (neg2 b7) (neg2 b48)
  have b32 : v 32 := u5x0 (d3041 v h) b35 b69 b66 (neg2 b92)
  have b19 : ¬ v 19 := u4x1 h.g1.c310 (neg2 b18) (neg2 b32) (neg2 b33)
  have b64 : ¬ v 64 := u4x2 h.g4.c800 b16 b19 (neg2 b65)
  have b20 : v 20 := u4x2 h.g4.c802 b16 b19 b61
  have b75 : ¬ v 75 := u3x2 (d2560 v h) b64 (neg2 b48)
  have b46 : ¬ v 46 := u4x2 h.g1.c353 (neg2 b18) (neg2 b20) (neg2 b48)
  exact u5x5 (d3320 v h) b46 b75 (neg2 b92) b49 b66

theorem d3457 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 92 ∨ v 66 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : ¬ v 49 := u6x0 (d3450 v h) (neg2 b92) b66 b63 (neg2 b7) (neg2 b60)
  have b5 : ¬ v 5 := u4x0 (d3411 v h) b63 (neg2 b7) (neg2 b60)
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b59 : v 59 := u5x0 (d3441 v h) b66 b63 (neg2 b7) (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1841 v h) b5 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b8 : v 8 := u13x0 (d3456 v h) (neg2 b33) b49 (neg2 b92) (neg2 b59) b66 (neg2 b89) (neg2 b65) (neg2 b13) b62 b63 (neg2 b7) (neg2 b48)
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8)
  have b6 : v 6 := u3x2 (d1860 v h) b14 (neg2 b59)
  have b74 : ¬ v 74 := u5x0 (d1946 v h) (neg2 b92) (neg2 b89) (neg2 b8) (neg2 b6)
  have b32 : ¬ v 32 := u7x0 (d3146 v h) (neg2 b6) (neg2 b13) (neg2 b7) (neg2 b89) b63 (neg2 b8)
  have b45 : ¬ v 45 := u6x2 (d2450 v h) (neg2 b6) b49 (neg2 b92) b66 (neg2 b8)
  have b64 : v 64 := u4x2 h.g6.c1185 b45 b63 b49
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b19 : v 19 := u4x1 h.g4.c800 b16 (neg2 b64) (neg2 b65)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b35 : v 35 := u5x1 (d3041 v h) b32 b69 b66 (neg2 b92)
  have b42 : v 42 := u8x0 (d3122 v h) (neg2 b73) b72 (neg2 b6) b66 (neg2 b92) b63 (neg2 b8)
  have b54 : ¬ v 54 := u8x0 (d2852 v h) (neg2 b19) b78 (neg2 b35) b66 (neg2 b18) (neg2 b92) (neg2 b33)
  have b40 : ¬ v 40 := u4x2 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b42)
  have b53 : ¬ v 53 := u6x4 (d2460 v h) b54 (neg2 b7) (neg2 b60) b62 (neg2 b8)
  have b36 : v 36 := u4x0 h.g5.c1042 b40 (neg2 b73) b62
  have b56 : v 56 := u5x1 (d2415 v h) b53 b78 b66 (neg2 b92)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b50 : ¬ v 50 := u4x2 h.g3.c552 (neg2 b36) (neg2 b42) (neg2 b56)
  exact u4x4 (d1595 v h) b50 b62 b80 b54

theorem d3458 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 14 ∨ v 61 ∨ v 33 ∨ v 49 ∨ ¬ v 92 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 62 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b75 : ¬ v 75 := u2x1 (d2864 v h) (neg2 b69)
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b26 : v 26 := u9x2 (d3000 v h) b31 b33 b61 (neg2 b68) (neg2 b89) (neg2 b13) b63 (neg2 b7)
  have b19 : v 19 := u6x1 (d3037 v h) b35 b31 (neg2 b89) (neg2 b65) b63
  have b39 : ¬ v 39 := u7x0 (d3452 v h) (neg2 b19) (neg2 b46) (neg2 b18) (neg2 b13) (neg2 b7) (neg2 b48)
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b42 : v 42 := u5x1 (d2396 v h) b39 b66 b72 (neg2 b92)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b36 : ¬ v 36 := u3x0 (d1824 v h) (neg2 b42) (neg2 b14)
  have b40 : v 40 := u4x1 h.g5.c1042 b36 (neg2 b73) b62
  have b52 : v 52 := u8x0 (d3001 v h) (neg2 b40) (neg2 b42) (neg2 b14) b78 (neg2 b89) b63 b62
  have b54 : ¬ v 54 := u8x0 (d3148 v h) (neg2 b40) (neg2 b42) b78 (neg2 b26) (neg2 b24) (neg2 b89) b63
  have b55 : ¬ v 55 := u4x3 h.g3.c581 (neg2 b45) (neg2 b48) (neg2 b52)
  exact u4x4 h.g6.c1261 b50 b54 b55 b62

theorem d3459 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 69 ∨ v 61 ∨ v 33 ∨ v 66 ∨ ¬ v 13 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b30 : v 30 := u4x0 (d2979 v h) b71 b61 b33
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b32 : ¬ v 32 := u3x1 (d1779 v h) (neg2 b7) (neg2 b30)
  have b35 : ¬ v 35 := u3x2 (d1782 v h) (neg2 b13) (neg2 b30)
  exact u4x4 h.g5.c999 b32 b66 (neg2 b70) b35

theorem d3460 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 33 ∨ v 49 ∨ ¬ v 92 ∨ ¬ v 59 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 62 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b69 : ¬ v 69 := u14x0 (d3458 v h) (neg2 b14) b61 b33 b49 (neg2 b92) b66 (neg2 b89) (neg2 b65) (neg2 b13) b62 b63 (neg2 b7) (neg2 b48)
  have b71 : v 71 := u7x0 (d3459 v h) b69 b61 b33 b66 (neg2 b13) (neg2 b7)
  have b31 : v 31 := u3x2 h.g7.c1416 (neg2 b89) (neg2 b71)
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b70 : ¬ v 70 := u4x2 h.g5.c934 b29 b33 b62
  have b34 : v 34 := u4x2 h.g5.c937 b29 b33 b62
  have b46 : ¬ v 46 := u4x2 h.g2.c500 (neg2 b32) (neg2 b34) (neg2 b48)
  have b39 : ¬ v 39 := u7x0 (d2983 v h) (neg2 b32) (neg2 b34) (neg2 b31) (neg2 b13) b63 (neg2 b7)
  have b75 : v 75 := u5x1 (d3320 v h) b46 (neg2 b92) b49 b66
  have b67 : v 67 := u4x2 h.g6.c1212 b46 b66 b49
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b42 : v 42 := u6x1 (d3234 v h) b39 (neg2 b44) (neg2 b92) b66 (neg2 b48)
  have b40 : v 40 := u5x0 (d2508 v h) (neg2 b73) b61 b62 (neg2 b75)
  have b52 : v 52 := u8x0 (d3001 v h) (neg2 b40) (neg2 b42) (neg2 b14) b78 (neg2 b89) b63 b62
  have b54 : ¬ v 54 := u8x0 (d3148 v h) (neg2 b40) (neg2 b42) b78 (neg2 b26) (neg2 b24) (neg2 b89) b63
  have b55 : ¬ v 55 := u8x7 (d1636 v h) b70 b29 b62 (neg2 b26) (neg2 b52) (neg2 b24) (neg2 b89)
  have b51 : v 51 := u4x0 h.g7.c1288 b54 b55 b61
  have b50 : v 50 := u4x0 h.g6.c1261 b54 b55 b62
  exact u4x4 h.g3.c568 (neg2 b43) (neg2 b44) (neg2 b50) (neg2 b51)

theorem d3461 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 66 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b59 : v 59 := u5x0 (d3441 v h) b66 b63 (neg2 b7) (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b5 : ¬ v 5 := u4x0 (d3411 v h) b63 (neg2 b7) (neg2 b60)
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1841 v h) b5 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b49 : ¬ v 49 := u6x0 (d3450 v h) (neg2 b92) b66 b63 (neg2 b7) (neg2 b60)
  have b33 : ¬ v 33 := u6x0 (d3457 v h) (neg2 b92) b66 b63 (neg2 b7) (neg2 b60)
  have b8 : v 8 := u13x0 (d3460 v h) b33 b49 (neg2 b92) (neg2 b59) b66 (neg2 b89) (neg2 b65) (neg2 b13) b62 b63 (neg2 b7) (neg2 b48)
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8)
  have b6 : v 6 := u9x0 (d3144 v h) b14 (neg2 b13) (neg2 b7) b66 (neg2 b89) b33 (neg2 b92) b63
  have b74 : ¬ v 74 := u5x0 (d1946 v h) (neg2 b92) (neg2 b89) (neg2 b8) (neg2 b6)
  have b32 : ¬ v 32 := u7x0 (d3146 v h) (neg2 b6) (neg2 b13) (neg2 b7) (neg2 b89) b63 (neg2 b8)
  have b45 : ¬ v 45 := u6x2 (d2450 v h) (neg2 b6) b49 (neg2 b92) b66 (neg2 b8)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b46 : ¬ v 46 := u3x1 (d1827 v h) (neg2 b43) (neg2 b8)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b35 : v 35 := u5x1 (d3041 v h) b32 b69 b66 (neg2 b92)
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b67 : v 67 := u4x2 h.g6.c1212 b46 b66 b49
  have b42 : v 42 := u8x0 (d3122 v h) (neg2 b73) b72 (neg2 b6) b66 (neg2 b92) b63 (neg2 b8)
  have b29 : v 29 := u4x0 h.g5.c934 b33 (neg2 b70) b62
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  have b36 : ¬ v 36 := u4x2 h.g2.c468 (neg2 b29) (neg2 b35) (neg2 b42)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b40 : v 40 := u4x1 h.g5.c1042 b36 (neg2 b73) b62
  have b54 : ¬ v 54 := u8x0 (d3148 v h) (neg2 b40) (neg2 b42) b78 (neg2 b26) (neg2 b24) (neg2 b89) b63
  have b53 : ¬ v 53 := u6x4 (d2460 v h) b54 (neg2 b7) (neg2 b60) b62 (neg2 b8)
  have b80 : v 80 := u4x2 (d1595 v h) b50 b62 b54
  exact u3x3 h.g8.c1444 (neg2 b92) (neg2 b80) b53

theorem d3462 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 91 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b32 : ¬ v 32 := u7x0 (d3146 v h) (neg2 b6) (neg2 b13) (neg2 b7) (neg2 b89) b63 (neg2 b8)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b71 : ¬ v 71 := u6x0 (d3286 v h) (neg2 b45) (neg2 b89) b32 b66 (neg2 b48)
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b64 : v 64 := u6x0 (d1709 v h) (neg2 b91) b32 b63 (neg2 b69) (neg2 b29)
  have b15 : ¬ v 15 := u5x1 (d2200 v h) (neg2 b8) b63 (neg2 b29) (neg2 b91)
  have b39 : v 39 := u7x0 (d2463 v h) (neg2 b45) (neg2 b48) b72 b66 (neg2 b89) (neg2 b91)
  have b18 : v 18 := u4x0 (d1911 v h) b90 (neg2 b64) (neg2 b65)
  have b19 : v 19 := u4x1 h.g4.c773 b15 (neg2 b64) (neg2 b65)
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b7) (neg2 b13) (neg2 b39)
  have b40 : ¬ v 40 := u4x3 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39)
  have b38 : ¬ v 38 := u4x2 h.g0.c222 (neg2 b6) (neg2 b8) (neg2 b39)
  have b73 : ¬ v 73 := u4x2 h.g6.c1098 b38 b40 b42
  have b74 : ¬ v 74 := u3x1 h.g7.c1417 (neg2 b89) b38
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d3463 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 77 ∨ ¬ v 91 ∨ ¬ v 13 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b46 : ¬ v 46 := u4x2 h.g0.c123 (neg2 b7) (neg2 b13) (neg2 b49)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d3464 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b5 : ¬ v 5 := u4x0 (d3411 v h) b63 (neg2 b7) (neg2 b60)
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1841 v h) b5 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b59 : v 59 := u5x0 (d3441 v h) b66 b63 (neg2 b7) (neg2 b60)
  have b92 : ¬ v 92 := u5x0 (d3461 v h) b66 b63 (neg2 b7) (neg2 b60)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b8 : v 8 := u3x2 h.g8.c1431 (neg2 b91) (neg2 b59)
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8)
  have b6 : v 6 := u3x2 (d1860 v h) b14 (neg2 b59)
  have b32 : ¬ v 32 := u7x0 (d3146 v h) (neg2 b6) (neg2 b13) (neg2 b7) (neg2 b89) b63 (neg2 b8)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b45 : ¬ v 45 := u11x0 (d3462 v h) (neg2 b6) (neg2 b8) (neg2 b91) b66 (neg2 b89) (neg2 b65) (neg2 b13) b63 (neg2 b7) (neg2 b48)
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b49 : ¬ v 49 := u5x0 (d3463 v h) b77 (neg2 b91) (neg2 b13) (neg2 b7)
  have b64 : v 64 := u4x2 h.g6.c1185 b45 b63 b49
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b53 : ¬ v 53 := u7x2 (d2459 v h) (neg2 b64) b62 (neg2 b91) (neg2 b65) b90 (neg2 b8)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b79 : ¬ v 79 := u3x1 h.g8.c1436 (neg2 b91) b53
  have b31 : v 31 := u7x1 (d3006 v h) b69 (neg2 b91) (neg2 b89) (neg2 b13) b63 (neg2 b7)
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b34 : v 34 := u4x2 h.g5.c1001 b32 b66 (neg2 b71)
  have b52 : v 52 := u3x2 h.g7.c1419 (neg2 b89) (neg2 b80)
  have b55 : v 55 := u4x2 h.g7.c1325 b53 b66 (neg2 b80)
  exact u4x4 h.g2.c518 (neg2 b31) (neg2 b34) (neg2 b52) (neg2 b55)

theorem d3465 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 47 ∨ ¬ v 49 ∨ ¬ v 18 ∨ ¬ v 92 ∨ ¬ v 66 ∨ ¬ v 89 ∨ v 62 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b61 : ¬ v 61 := u4x2 (d3135 v h) (neg2 b89) (neg2 b22) (neg2 b68)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b54 : v 54 := u6x0 (d3187 v h) (neg2 b24) b59 b61 (neg2 b89) (neg2 b66)
  have b19 : v 19 := u4x1 h.g4.c796 b16 b59 b61
  have b33 : ¬ v 33 := u8x6 (d3185 v h) (neg2 b49) (neg2 b54) (neg2 b47) (neg2 b89) b69 b78 b63
  have b70 : v 70 := u8x0 (d2643 v h) (neg2 b92) (neg2 b19) (neg2 b18) b59 b61 (neg2 b7) b69
  exact u4x4 h.g5.c934 b29 b33 (neg2 b70) b62

theorem d3466 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 50 ∨ ¬ v 47 ∨ ¬ v 49 ∨ v 61 ∨ ¬ v 92 ∨ v 69 ∨ v 78 ∨ v 72 ∨ ¬ v 89 ∨ ¬ v 13 ∨ v 62 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b54 : ¬ v 54 := u8x1 (d3185 v h) (neg2 b49) (neg2 b47) (neg2 b89) b69 b78 (neg2 b33) b63
  have b31 : v 31 := u4x0 h.g5.c975 b63 b34 b35
  have b80 : v 80 := u4x2 (d1595 v h) b50 b62 b54
  have b55 : v 55 := u4x2 h.g6.c1261 b50 b54 b62
  have b39 : v 39 := u10x0 (d2972 v h) b72 b61 (neg2 b92) (neg2 b31) (neg2 b33) (neg2 b49) (neg2 b47) (neg2 b13) b63
  have b53 : v 53 := u3x2 h.g8.c1444 (neg2 b92) (neg2 b80)
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b7) (neg2 b13) (neg2 b39)
  have b38 : ¬ v 38 := u5x1 (d3060 v h) (neg2 b80) (neg2 b39) (neg2 b89) (neg2 b92)
  have b41 : ¬ v 41 := u4x1 h.g3.c563 (neg2 b39) (neg2 b53) (neg2 b55)
  exact u4x4 h.g5.c1083 b38 b63 b41 b42

theorem d3467 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 18 ∨ ¬ v 92 ∨ ¬ v 66 ∨ ¬ v 89 ∨ ¬ v 13 ∨ v 62 ∨ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b6 : ¬ v 6 := u3x2 (d1808 v h) (neg2 b22) (neg2 b24)
  have b61 : ¬ v 61 := u4x2 (d3135 v h) (neg2 b89) (neg2 b22) (neg2 b68)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b11 : ¬ v 11 := u4x0 h.g0.c126 (neg2 b13) (neg2 b48) (neg2 b49)
  have b43 : ¬ v 43 := u4x0 (d3267 v h) (neg2 b49) b6 (neg2 b48)
  have b47 : v 47 := u7x3 (d2404 v h) b5 b43 (neg2 b49) b11 (neg2 b7) (neg2 b92)
  have b59 : v 59 := u10x0 (d3465 v h) (neg2 b47) (neg2 b49) (neg2 b18) (neg2 b92) (neg2 b66) (neg2 b89) b62 b63 (neg2 b7)
  have b14 : v 14 := u4x3 h.g3.c702 b6 b63 (neg2 b59)
  have b52 : v 52 := u8x0 (d2975 v h) b78 (neg2 b14) (neg2 b49) (neg2 b47) (neg2 b89) b63 b62
  have b50 : ¬ v 50 := u4x2 h.g2.c443 (neg2 b22) (neg2 b24) (neg2 b52)
  have b33 : ¬ v 33 := u15x0 (d3466 v h) b50 (neg2 b47) (neg2 b49) b61 (neg2 b92) b69 b78 b72 (neg2 b89) (neg2 b13) b62 b63 (neg2 b7) (neg2 b48)
  have b70 : ¬ v 70 := u4x2 h.g5.c934 b29 b33 b62
  have b34 : v 34 := u4x2 h.g5.c937 b29 b33 b62
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b31 : v 31 := u3x2 h.g7.c1416 (neg2 b89) (neg2 b71)
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b39 : v 39 := u13x1 (d3167 v h) (neg2 b49) (neg2 b14) (neg2 b32) (neg2 b31) (neg2 b47) b78 b72 (neg2 b22) b62 (neg2 b89) (neg2 b92) b63
  exact u7x7 (d2983 v h) (neg2 b39) (neg2 b32) (neg2 b34) (neg2 b31) (neg2 b13) b63 (neg2 b7)

theorem d3468 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 33 ∨ v 77 ∨ v 46 ∨ ¬ v 54 ∨ v 49 ∨ v 78 ∨ ¬ v 89 ∨ v 63 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b47 : v 47 := u4x1 h.g6.c1233 b46 (neg2 b76) b49
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  exact u8x8 (d3347 v h) (neg2 b45) b34 (neg2 b54) (neg2 b47) (neg2 b89) (neg2 b33) b78 b63

theorem d3469 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  exact u3x3 (d2318 v h) (neg2 b66) (neg2 b43) (neg2 b44)

theorem d3470 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 49 ∨ ¬ v 18 ∨ ¬ v 92 ∨ ¬ v 66 ∨ ¬ v 89 ∨ v 62 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b61 : ¬ v 61 := u4x2 (d3135 v h) (neg2 b89) (neg2 b22) (neg2 b68)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b54 : v 54 := u6x0 (d3187 v h) (neg2 b24) b59 b61 (neg2 b89) (neg2 b66)
  have b46 : ¬ v 46 := u5x0 (d3413 v h) (neg2 b18) b61 b59 (neg2 b7)
  have b19 : v 19 := u4x1 h.g4.c796 b16 b59 b61
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b70 : v 70 := u8x0 (d2643 v h) (neg2 b92) (neg2 b19) (neg2 b18) b59 b61 (neg2 b7) b69
  have b33 : ¬ v 33 := u10x1 (d3468 v h) b75 b77 b46 (neg2 b54) b49 b78 (neg2 b89) b63 (neg2 b48)
  exact u4x4 h.g5.c934 b29 b33 (neg2 b70) b62

theorem d3471 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 54 ∨ ¬ v 33 ∨ v 49 ∨ ¬ v 92 ∨ v 75 ∨ v 78 ∨ ¬ v 89 ∨ v 63 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  exact u10x10 (d3468 v h) b75 (neg2 b33) b77 b46 (neg2 b54) b49 b78 (neg2 b89) b63 (neg2 b48)

theorem d3472 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 73 ∨ v 39 ∨ ¬ v 54 ∨ ¬ v 33 ∨ ¬ v 14 ∨ v 78 ∨ ¬ v 89 ∨ v 62 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b52 : ¬ v 52 := u4x2 h.g2.c517 (neg2 b31) (neg2 b33) (neg2 b54)
  have b42 : v 42 := u6x0 (d2969 v h) (neg2 b73) b39 (neg2 b31) (neg2 b33) b63
  have b40 : ¬ v 40 := u8x1 (d3001 v h) b52 (neg2 b42) (neg2 b14) b78 (neg2 b89) b63 b62
  have b36 : ¬ v 36 := u3x0 (d1824 v h) (neg2 b42) (neg2 b14)
  exact u4x4 h.g5.c1042 b36 b40 (neg2 b73) b62

theorem d3473 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 33 ∨ ¬ v 14 ∨ v 49 ∨ v 61 ∨ ¬ v 18 ∨ ¬ v 92 ∨ v 75 ∨ v 69 ∨ v 78 ∨ v 72 ∨ ¬ v 89 ∨ ¬ v 13 ∨ v 62 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b46 : v 46 := u10x0 (d3471 v h) (neg2 b54) (neg2 b33) b49 (neg2 b92) b75 b78 (neg2 b89) b63 (neg2 b48)
  have b20 : ¬ v 20 := u4x1 h.g1.c353 (neg2 b18) (neg2 b46) (neg2 b48)
  have b19 : v 19 := u4x1 h.g4.c802 b16 b20 b61
  have b39 : ¬ v 39 := u7x0 (d3452 v h) (neg2 b19) (neg2 b46) (neg2 b18) (neg2 b13) (neg2 b7) (neg2 b48)
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b31 : ¬ v 31 := u10x0 (d3472 v h) (neg2 b73) b39 (neg2 b54) (neg2 b33) (neg2 b14) b78 (neg2 b89) b62 b63
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b56 : ¬ v 56 := u4x3 h.g3.c524 (neg2 b33) (neg2 b35) (neg2 b54)
  have b42 : ¬ v 42 := u6x0 (d2991 v h) (neg2 b14) (neg2 b73) (neg2 b35) (neg2 b33) b62
  have b38 : v 38 := u7x1 (d3022 v h) (neg2 b73) (neg2 b35) (neg2 b14) (neg2 b33) b63 b62
  have b52 : v 52 := u5x0 (d2004 v h) b56 (neg2 b89) b63 b78
  have b40 : v 40 := u4x1 h.g6.c1125 b39 (neg2 b73) b42
  exact u4x4 h.g3.c559 (neg2 b38) (neg2 b40) (neg2 b52) (neg2 b54)

theorem d3474 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 14 ∨ ¬ v 45 ∨ ¬ v 24 ∨ v 78 ∨ ¬ v 22 ∨ ¬ v 89 ∨ v 62 ∨ v 63 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b52 : v 52 := u7x0 (d2996 v h) b54 b78 (neg2 b14) (neg2 b89) b63 b62
  have b50 : ¬ v 50 := u4x2 h.g2.c443 (neg2 b22) (neg2 b24) (neg2 b52)
  have b55 : ¬ v 55 := u4x3 h.g3.c581 (neg2 b45) (neg2 b48) (neg2 b52)
  exact u4x4 h.g6.c1261 b50 b54 b55 b62

theorem d3475 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 66 ∨ ¬ v 89 ∨ ¬ v 65 ∨ ¬ v 13 ∨ v 62 ∨ v 5 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b61 : ¬ v 61 := u4x2 (d3135 v h) (neg2 b89) (neg2 b22) (neg2 b68)
  have b6 : ¬ v 6 := u3x2 (d1808 v h) (neg2 b22) (neg2 b24)
  have b49 : ¬ v 49 := u11x0 (d3467 v h) (neg2 b18) (neg2 b92) (neg2 b66) (neg2 b89) (neg2 b13) b62 b5 b63 (neg2 b7) (neg2 b48)
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  have b59 : v 59 := u10x0 (d3470 v h) b49 (neg2 b18) (neg2 b92) (neg2 b66) (neg2 b89) b62 b63 (neg2 b7) (neg2 b48)
  have b14 : v 14 := u4x3 h.g3.c702 b6 b63 (neg2 b59)
  have b54 : v 54 := u10x0 (d3474 v h) (neg2 b14) (neg2 b45) (neg2 b24) b78 (neg2 b22) (neg2 b89) b62 b63 (neg2 b48)
  have b33 : ¬ v 33 := u17x1 (d3473 v h) (neg2 b54) (neg2 b14) b49 b61 (neg2 b18) (neg2 b92) b75 b69 b78 b72 (neg2 b89) (neg2 b13) b62 b63 (neg2 b7) (neg2 b48)
  have b70 : ¬ v 70 := u4x2 h.g5.c934 b29 b33 b62
  have b34 : v 34 := u4x2 h.g5.c937 b29 b33 b62
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b31 : ¬ v 31 := u4x0 h.g2.c497 (neg2 b34) (neg2 b45) (neg2 b48)
  exact u3x3 h.g7.c1416 (neg2 b89) (neg2 b71) b31

theorem d3476 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 67 ∨ ¬ v 60 ∨ v 62 ∨ ¬ v 7 ∨ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : ¬ v 8 := u7x5 (d3190 v h) b54 b67 b68 b62 (neg2 b7) (neg2 b60)
  exact u3x3 (d1864 v h) b67 b68 b8

theorem d3477 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 59 ∨ ¬ v 33 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u4x0 (d3411 v h) b63 (neg2 b7) (neg2 b60)
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b66 : v 66 := u4x0 (d3464 v h) b63 (neg2 b7) (neg2 b60)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b28 : ¬ v 28 := u3x0 (d1776 v h) (neg2 b13) (neg2 b23)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b62 : ¬ v 62 := u3x1 (d1841 v h) b5 (neg2 b60)
  have b47 : v 47 := u4x1 h.g6.c1174 b44 b59 b61
  have b54 : ¬ v 54 := u8x1 (d3185 v h) (neg2 b49) (neg2 b47) (neg2 b89) b69 b78 (neg2 b33) b63
  have b24 : ¬ v 24 := u6x1 (d3187 v h) b54 b59 b61 (neg2 b89) (neg2 b66)
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b67 : ¬ v 67 := u4x2 h.g4.c891 b24 b63 b28
  exact u6x6 (d3476 v h) b68 b67 (neg2 b60) b62 (neg2 b7) b54

theorem d3478 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 33 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u4x0 (d3411 v h) b63 (neg2 b7) (neg2 b60)
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b46 : ¬ v 46 := u4x2 h.g0.c123 (neg2 b7) (neg2 b13) (neg2 b49)
  have b66 : v 66 := u4x0 (d3464 v h) b63 (neg2 b7) (neg2 b60)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b28 : ¬ v 28 := u3x0 (d1776 v h) (neg2 b13) (neg2 b23)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b62 : ¬ v 62 := u3x1 (d1841 v h) b5 (neg2 b60)
  have b6 : v 6 := u3x2 h.g7.c1414 (neg2 b89) (neg2 b61)
  have b68 : ¬ v 68 := u4x3 (d3135 v h) (neg2 b89) (neg2 b22) (neg2 b61)
  have b24 : ¬ v 24 := u3x1 (d1808 v h) (neg2 b22) (neg2 b6)
  have b67 : ¬ v 67 := u4x2 h.g4.c891 b24 b63 b28
  have b47 : v 47 := u4x1 h.g6.c1228 b46 b67 b68
  have b54 : v 54 := u6x5 (d3476 v h) b68 b67 (neg2 b60) b62 (neg2 b7)
  exact u8x8 (d3185 v h) (neg2 b49) (neg2 b54) (neg2 b47) (neg2 b89) b69 b78 (neg2 b33) b63

theorem d3479 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 59 ∨ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr z))
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : ¬ v 91 := u3x0 h.g8.c1431 (neg2 b59) b8
  exact u3x3 h.g7.c1420 b90 b91 b92

theorem d3480 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : ¬ v 5 := u4x0 (d3411 v h) b63 (neg2 b7) (neg2 b60)
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b46 : ¬ v 46 := u4x2 h.g0.c123 (neg2 b7) (neg2 b13) (neg2 b49)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1841 v h) b5 (neg2 b60)
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b66 : v 66 := u4x0 (d3464 v h) b63 (neg2 b7) (neg2 b60)
  have b92 : ¬ v 92 := u10x0 (d3475 v h) (neg2 b66) (neg2 b89) (neg2 b65) (neg2 b13) b62 b5 b63 (neg2 b7) (neg2 b48)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b28 : ¬ v 28 := u3x0 (d1776 v h) (neg2 b13) (neg2 b23)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b61 : ¬ v 61 := u6x0 (d3478 v h) (neg2 b33) (neg2 b49) b63 (neg2 b7) (neg2 b60)
  have b59 : v 59 := u7x1 (d3477 v h) b61 (neg2 b33) (neg2 b49) b63 (neg2 b7) (neg2 b60)
  have b8 : v 8 := u3x0 (d3479 v h) (neg2 b59) b92
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8)
  have b6 : v 6 := u3x2 (d1860 v h) b14 (neg2 b59)
  have b24 : ¬ v 24 := u3x1 (d1808 v h) (neg2 b22) (neg2 b6)
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b67 : ¬ v 67 := u4x2 h.g4.c891 b24 b63 b28
  have b47 : v 47 := u4x1 h.g6.c1228 b46 b67 b68
  have b54 : v 54 := u6x5 (d3476 v h) b68 b67 (neg2 b60) b62 (neg2 b7)
  exact u8x8 (d3185 v h) (neg2 b49) (neg2 b54) (neg2 b47) (neg2 b89) b69 b78 (neg2 b33) b63

theorem d3481 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 71 ∨ v 33 ∨ v 28 ∨ ¬ v 23 ∨ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b32 : ¬ v 32 := u3x1 (d1779 v h) (neg2 b7) (neg2 b30)
  have b24 : ¬ v 24 := u4x1 h.g1.c385 (neg2 b23) (neg2 b30) (neg2 b31)
  have b67 : v 67 := u4x2 h.g5.c1013 b32 b33 (neg2 b71)
  exact u4x4 h.g4.c891 b24 b63 (neg2 b67) b28

theorem d3482 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b5 : ¬ v 5 := u4x0 (d3411 v h) b63 (neg2 b7) (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1841 v h) b5 (neg2 b60)
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b66 : v 66 := u4x0 (d3464 v h) b63 (neg2 b7) (neg2 b60)
  have b92 : ¬ v 92 := u10x0 (d3475 v h) (neg2 b66) (neg2 b89) (neg2 b65) (neg2 b13) b62 b5 b63 (neg2 b7) (neg2 b48)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b28 : ¬ v 28 := u3x0 (d1776 v h) (neg2 b13) (neg2 b23)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b33 : ¬ v 33 := u5x0 (d3480 v h) (neg2 b49) b63 (neg2 b7) (neg2 b60)
  have b70 : ¬ v 70 := u4x2 h.g5.c934 b29 b33 b62
  have b34 : v 34 := u4x2 h.g5.c937 b29 b33 b62
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b31 : v 31 := u3x2 h.g7.c1416 (neg2 b89) (neg2 b71)
  have b45 : ¬ v 45 := u4x2 h.g2.c497 (neg2 b31) (neg2 b34) (neg2 b48)
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b91 : ¬ v 91 := u5x2 (d3463 v h) (neg2 b49) b77 (neg2 b13) (neg2 b7)
  have b90 : v 90 := u3x0 h.g7.c1420 b91 b92
  have b8 : v 8 := u2x1 (d1888 v h) (neg2 b90)
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8)
  have b30 : ¬ v 30 := u8x0 (d3481 v h) (neg2 b31) (neg2 b71) b33 b28 (neg2 b23) b63 (neg2 b7)
  have b59 : v 59 := u4x3 (d2290 v h) b30 b33 b70
  have b6 : v 6 := u3x2 (d1860 v h) b14 (neg2 b59)
  have b24 : ¬ v 24 := u3x1 (d1808 v h) (neg2 b22) (neg2 b6)
  have b32 : ¬ v 32 := u7x0 (d3146 v h) (neg2 b6) (neg2 b13) (neg2 b7) (neg2 b89) b63 (neg2 b8)
  have b67 : ¬ v 67 := u4x2 h.g4.c891 b24 b63 b28
  exact u4x4 h.g5.c1013 b32 b33 b67 (neg2 b71)

theorem d3484 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 61 ∨ v 59 ∨ ¬ v 33 ∨ v 49 ∨ ¬ v 66 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b54 : v 54 := u6x0 (d3187 v h) (neg2 b24) b59 b61 (neg2 b89) (neg2 b66)
  have b31 : ¬ v 31 := u6x5 (d2123 v h) (neg2 b33) (neg2 b24) b59 (neg2 b45) b61
  have b44 : ¬ v 44 := u4x2 h.g2.c427 (neg2 b23) (neg2 b24) (neg2 b45)
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b47 : v 47 := u4x1 h.g6.c1176 b44 b59 b49
  exact u8x8 (d2008 v h) (neg2 b54) (neg2 b45) (neg2 b47) (neg2 b33) (neg2 b89) (neg2 b35) b63 b78

theorem d3485 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b5 : ¬ v 5 := u4x0 (d3411 v h) b63 (neg2 b7) (neg2 b60)
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b66 : v 66 := u4x0 (d3464 v h) b63 (neg2 b7) (neg2 b60)
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b49 : ¬ v 49 := u4x0 (d3482 v h) b63 (neg2 b7) (neg2 b60)
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b28 : ¬ v 28 := u3x0 (d1776 v h) (neg2 b13) (neg2 b23)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b62 : ¬ v 62 := u3x1 (d1841 v h) b5 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b24 : ¬ v 24 := u8x0 (d3484 v h) b61 b59 (neg2 b33) b49 (neg2 b66) (neg2 b89) b63
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b67 : ¬ v 67 := u4x2 h.g4.c891 b24 b63 b28
  have b47 : v 47 := u6x0 (d2014 v h) b59 b61 (neg2 b89) b24 (neg2 b66)
  have b54 : v 54 := u6x5 (d3476 v h) b68 b67 (neg2 b60) b62 (neg2 b7)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  exact u8x8 (d3347 v h) (neg2 b45) b34 (neg2 b54) (neg2 b47) (neg2 b89) (neg2 b33) b78 b63

theorem d3486 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b5 : ¬ v 5 := u4x0 (d3411 v h) b63 (neg2 b7) (neg2 b60)
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b66 : v 66 := u4x0 (d3464 v h) b63 (neg2 b7) (neg2 b60)
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b49 : ¬ v 49 := u4x0 (d3482 v h) b63 (neg2 b7) (neg2 b60)
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b28 : ¬ v 28 := u3x0 (d1776 v h) (neg2 b13) (neg2 b23)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b62 : ¬ v 62 := u3x1 (d1841 v h) b5 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b61 : v 61 := u6x0 (d3485 v h) b59 (neg2 b33) b63 (neg2 b7) (neg2 b60)
  have b6 : v 6 := u3x2 h.g7.c1414 (neg2 b89) (neg2 b61)
  have b68 : ¬ v 68 := u4x3 (d3135 v h) (neg2 b89) (neg2 b22) (neg2 b61)
  have b24 : ¬ v 24 := u3x1 (d1808 v h) (neg2 b22) (neg2 b6)
  have b67 : ¬ v 67 := u4x2 h.g4.c891 b24 b63 b28
  have b47 : v 47 := u5x0 (d3349 v h) b67 b59 b49 (neg2 b7)
  have b54 : v 54 := u6x5 (d3476 v h) b68 b67 (neg2 b60) b62 (neg2 b7)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  exact u8x8 (d3347 v h) (neg2 b45) b34 (neg2 b54) (neg2 b47) (neg2 b89) (neg2 b33) b78 b63

theorem d3487 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b5 : ¬ v 5 := u4x0 (d3411 v h) b63 (neg2 b7) (neg2 b60)
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b66 : v 66 := u4x0 (d3464 v h) b63 (neg2 b7) (neg2 b60)
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b49 : ¬ v 49 := u4x0 (d3482 v h) b63 (neg2 b7) (neg2 b60)
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1841 v h) b5 (neg2 b60)
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b92 : ¬ v 92 := u10x0 (d3475 v h) (neg2 b66) (neg2 b89) (neg2 b65) (neg2 b13) b62 b5 b63 (neg2 b7) (neg2 b48)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b28 : ¬ v 28 := u3x0 (d1776 v h) (neg2 b13) (neg2 b23)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b59 : v 59 := u5x0 (d3486 v h) (neg2 b33) b63 (neg2 b7) (neg2 b60)
  have b8 : v 8 := u3x0 (d3479 v h) (neg2 b59) b92
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8)
  have b6 : v 6 := u3x2 (d1860 v h) b14 (neg2 b59)
  have b24 : ¬ v 24 := u3x1 (d1808 v h) (neg2 b22) (neg2 b6)
  have b46 : ¬ v 46 := u4x3 h.g1.c243 (neg2 b6) (neg2 b8) (neg2 b45)
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b67 : ¬ v 67 := u4x2 h.g4.c891 b24 b63 b28
  have b47 : v 47 := u4x1 h.g6.c1228 b46 b67 b68
  have b54 : v 54 := u6x5 (d3476 v h) b68 b67 (neg2 b60) b62 (neg2 b7)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  exact u8x8 (d3347 v h) (neg2 b45) b34 (neg2 b54) (neg2 b47) (neg2 b89) (neg2 b33) b78 b63

theorem d3488 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b5 : ¬ v 5 := u4x0 (d3411 v h) b63 (neg2 b7) (neg2 b60)
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b62 : ¬ v 62 := u3x1 (d1841 v h) b5 (neg2 b60)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b66 : v 66 := u4x0 (d3464 v h) b63 (neg2 b7) (neg2 b60)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b49 : ¬ v 49 := u4x0 (d3482 v h) b63 (neg2 b7) (neg2 b60)
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  have b33 : ¬ v 33 := u4x0 (d3487 v h) b63 (neg2 b7) (neg2 b60)
  have b70 : ¬ v 70 := u4x2 h.g5.c934 b29 b33 b62
  have b34 : v 34 := u4x2 h.g5.c937 b29 b33 b62
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b31 : ¬ v 31 := u4x0 h.g2.c497 (neg2 b34) (neg2 b45) (neg2 b48)
  exact u3x3 h.g7.c1416 (neg2 b89) (neg2 b71) b31

theorem d3490 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 5 ∨ v 12 ∨ ¬ v 89 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u3x2 h.g7.c1414 (neg2 b89) (neg2 b61)
  have b8 : v 8 := u3x2 (d1871 v h) (neg2 b61) b12
  exact u4x4 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d3492 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ v 61 ∨ ¬ v 5 ∨ ¬ v 33 ∨ ¬ v 91 ∨ ¬ v 89 ∨ v 72 ∨ v 69 ∨ v 66 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b39 : v 39 := u7x0 (d2463 v h) (neg2 b45) (neg2 b48) b72 b66 (neg2 b89) (neg2 b91)
  have b40 : v 40 := u7x1 (d2397 v h) (neg2 b39) (neg2 b89) (neg2 b5) b72 (neg2 b7) b61
  have b32 : ¬ v 32 := u4x0 h.g2.c478 (neg2 b33) (neg2 b39) (neg2 b40)
  have b71 : ¬ v 71 := u6x0 (d3286 v h) (neg2 b45) (neg2 b89) b32 b66 (neg2 b48)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d3493 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 33 ∨ v 12 ∨ v 44 ∨ ¬ v 91 ∨ ¬ v 89 ∨ v 72 ∨ v 69 ∨ v 75 ∨ v 66 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b61 : ¬ v 61 := u5x0 (d3490 v h) (neg2 b5) b12 (neg2 b89) (neg2 b7)
  have b45 : ¬ v 45 := u11x0 (d3492 v h) b61 (neg2 b5) (neg2 b33) (neg2 b91) (neg2 b89) b72 b69 b66 (neg2 b7) (neg2 b48)
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b47 : v 47 := u4x1 h.g6.c1177 b44 (neg2 b76) b61
  have b32 : ¬ v 32 := u4x0 h.g2.c499 (neg2 b33) (neg2 b46) (neg2 b47)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b71 : ¬ v 71 := u4x3 h.g5.c1001 b32 b66 b34
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d3494 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 42 ∨ v 37 ∨ ¬ v 39 ∨ ¬ v 77 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 44 ∨ v 66 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b47 : v 47 := u4x1 h.g6.c1175 b44 b59 (neg2 b77)
  have b40 : v 40 := u4x1 h.g5.c1068 b37 b59 b42
  have b32 : v 32 := u6x2 (d3424 v h) (neg2 b47) (neg2 b49) (neg2 b33) b66 (neg2 b48)
  exact u4x4 h.g2.c478 (neg2 b32) (neg2 b33) (neg2 b39) (neg2 b40)

theorem d3495 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 13 ∨ ¬ v 33 ∨ v 44 ∨ v 64 ∨ v 92 ∨ ¬ v 89 ∨ v 72 ∨ v 69 ∨ v 66 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b77 : v 77 := u5x1 (d3463 v h) (neg2 b49) (neg2 b91) (neg2 b13) (neg2 b7)
  have b45 : v 45 := u3x2 h.g7.c1418 (neg2 b89) (neg2 b77)
  have b39 : v 39 := u7x0 (d2463 v h) (neg2 b45) (neg2 b48) b72 b66 (neg2 b89) (neg2 b91)
  have b37 : ¬ v 37 := u3x0 (d1785 v h) (neg2 b39) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b7) (neg2 b13) (neg2 b39)
  have b59 : v 59 := u10x0 (d3494 v h) b42 b37 (neg2 b39) (neg2 b77) (neg2 b49) (neg2 b33) b44 b66 (neg2 b48)
  have b8 : v 8 := u3x0 (d3479 v h) (neg2 b59) b92
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8)
  have b6 : v 6 := u3x2 (d1860 v h) b14 (neg2 b59)
  have b38 : ¬ v 38 := u4x2 h.g0.c222 (neg2 b6) (neg2 b8) (neg2 b39)
  have b40 : v 40 := u4x1 h.g6.c1095 b38 b64 b42
  have b32 : ¬ v 32 := u4x0 h.g2.c478 (neg2 b33) (neg2 b39) (neg2 b40)
  have b71 : ¬ v 71 := u6x0 (d3286 v h) (neg2 b45) (neg2 b89) b32 b66 (neg2 b48)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d3496 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 34 ∨ ¬ v 91 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b71 : ¬ v 71 := u4x3 h.g5.c1001 b32 b66 b34
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d3497 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 13 ∨ ¬ v 33 ∨ ¬ v 89 ∨ ¬ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b92 : ¬ v 92 := u3x0 h.g8.c1440 (neg2 b65) b18
  have b64 : ¬ v 64 := u4x2 h.g4.c809 b18 b66 (neg2 b65)
  have b20 : v 20 := u4x2 h.g4.c821 b18 (neg2 b63) (neg2 b65)
  have b44 : ¬ v 44 := u4x2 h.g1.c346 (neg2 b16) (neg2 b20) (neg2 b48)
  have b49 : ¬ v 49 := u12x0 (d3495 v h) (neg2 b13) (neg2 b33) b44 b64 b92 (neg2 b89) b72 b69 b66 (neg2 b7) (neg2 b48)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b47 : v 47 := u4x1 h.g6.c1176 b44 b59 b49
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b32 : v 32 := u4x0 (d3496 v h) b34 (neg2 b91) (neg2 b63)
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  have b76 : ¬ v 76 := u4x2 h.g6.c1215 b46 b66 b49
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b45 : v 45 := u3x2 h.g7.c1418 (neg2 b89) (neg2 b77)
  have b39 : v 39 := u7x0 (d2463 v h) (neg2 b45) (neg2 b48) b72 b66 (neg2 b89) (neg2 b91)
  have b37 : ¬ v 37 := u3x0 (d1785 v h) (neg2 b39) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b7) (neg2 b13) (neg2 b39)
  have b40 : ¬ v 40 := u4x3 h.g2.c478 (neg2 b32) (neg2 b33) (neg2 b39)
  exact u4x4 h.g5.c1068 b37 b40 b59 b42

theorem d3498 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 49 ∨ ¬ v 33 ∨ ¬ v 91 ∨ v 64 ∨ ¬ v 89 ∨ ¬ v 63 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b47 : v 47 := u4x1 h.g6.c1203 b45 b64 b49
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b32 : v 32 := u4x0 (d3496 v h) b34 (neg2 b91) (neg2 b63)
  exact u4x4 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b46) (neg2 b47)

theorem d3499 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 89 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b63 : v 63 := u3x0 (d3488 v h) (neg2 b7) (neg2 b60)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b20 : v 20 := u4x2 h.g4.c821 b18 (neg2 b63) (neg2 b65)
  have b12 : ¬ v 12 := u3x1 (d1805 v h) (neg2 b20) (neg2 b15)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b44 : ¬ v 44 := u4x2 h.g1.c346 (neg2 b16) (neg2 b20) (neg2 b48)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b92 : ¬ v 92 := u3x0 h.g8.c1440 (neg2 b65) b18
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b64 : ¬ v 64 := u4x2 h.g4.c809 b18 b66 (neg2 b65)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b5 : ¬ v 5 := u12x0 (d3493 v h) (neg2 b33) b12 b44 (neg2 b91) (neg2 b89) b72 b69 b75 b66 (neg2 b7) (neg2 b48)
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b49 : ¬ v 49 := u12x0 (d3495 v h) (neg2 b13) (neg2 b33) b44 b64 b92 (neg2 b89) b72 b69 b66 (neg2 b7) (neg2 b48)
  have b59 : v 59 := u7x0 (d3497 v h) (neg2 b13) (neg2 b33) (neg2 b89) (neg2 b63) (neg2 b7) (neg2 b48)
  have b8 : v 8 := u3x0 (d3479 v h) (neg2 b59) b92
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8)
  have b6 : v 6 := u3x2 (d1860 v h) b14 (neg2 b59)
  have b45 : v 45 := u8x0 (d3498 v h) b49 (neg2 b33) (neg2 b91) b64 (neg2 b89) (neg2 b63) (neg2 b48)
  have b39 : v 39 := u7x0 (d2463 v h) (neg2 b45) (neg2 b48) b72 b66 (neg2 b89) (neg2 b91)
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b7) (neg2 b13) (neg2 b39)
  have b38 : ¬ v 38 := u4x2 h.g0.c222 (neg2 b6) (neg2 b8) (neg2 b39)
  have b40 : v 40 := u4x1 h.g6.c1095 b38 b64 b42
  have b32 : ¬ v 32 := u4x0 h.g2.c478 (neg2 b33) (neg2 b39) (neg2 b40)
  have b71 : ¬ v 71 := u6x0 (d3286 v h) (neg2 b45) (neg2 b89) b32 b66 (neg2 b48)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d3500 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 59 ∨ v 33 ∨ v 12 ∨ ¬ v 91 ∨ v 64 ∨ ¬ v 89 ∨ v 69 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b61 : ¬ v 61 := u5x0 (d3490 v h) (neg2 b5) b12 (neg2 b89) (neg2 b7)
  have b70 : v 70 := u6x0 (d2951 v h) b33 b64 b59 b69 (neg2 b5)
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  exact u3x3 (d1779 v h) (neg2 b7) (neg2 b32) (neg2 b30)

theorem d3501 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 49 ∨ ¬ v 89 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : ¬ v 33 := u4x0 (d3499 v h) (neg2 b89) (neg2 b7) (neg2 b60)
  have b63 : v 63 := u3x0 (d3488 v h) (neg2 b7) (neg2 b60)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b20 : v 20 := u4x2 h.g4.c821 b18 (neg2 b63) (neg2 b65)
  have b12 : ¬ v 12 := u3x1 (d1805 v h) (neg2 b20) (neg2 b15)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b92 : ¬ v 92 := u3x0 h.g8.c1440 (neg2 b65) b18
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b64 : ¬ v 64 := u4x2 h.g4.c809 b18 b66 (neg2 b65)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b5 : ¬ v 5 := u9x0 (d3500 v h) b59 b33 b12 (neg2 b91) b64 (neg2 b89) b69 (neg2 b7)
  have b62 : ¬ v 62 := u3x1 (d1841 v h) b5 (neg2 b60)
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b31 : ¬ v 31 := u10x7 (d2764 v h) (neg2 b13) (neg2 b89) b62 b59 (neg2 b91) (neg2 b48) (neg2 b7) (neg2 b49) b75
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b35 : v 35 := u4x3 h.g5.c987 b31 b33 b64
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b32 : ¬ v 32 := u4x2 h.g0.c81 (neg2 b7) (neg2 b13) (neg2 b35)
  exact u3x3 h.g8.c1433 (neg2 b91) (neg2 b70) b32

theorem d3502 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 8 ∨ ¬ v 49 ∨ v 33 ∨ v 12 ∨ ¬ v 91 ∨ ¬ v 89 ∨ v 69 ∨ v 75 ∨ v 66 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b61 : ¬ v 61 := u5x0 (d3490 v h) (neg2 b5) b12 (neg2 b89) (neg2 b7)
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b46 : ¬ v 46 := u7x0 (d3176 v h) (neg2 b65) (neg2 b49) (neg2 b5) (neg2 b7) (neg2 b91) (neg2 b8)
  have b32 : ¬ v 32 := u6x0 (d3141 v h) b61 b6 (neg2 b7) (neg2 b5) b33
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b45 : v 45 := u3x2 h.g7.c1418 (neg2 b89) (neg2 b77)
  exact u6x6 (d3286 v h) (neg2 b71) (neg2 b45) (neg2 b89) b32 b66 (neg2 b48)

theorem d3503 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 89 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b33 : ¬ v 33 := u4x0 (d3499 v h) (neg2 b89) (neg2 b7) (neg2 b60)
  have b63 : v 63 := u3x0 (d3488 v h) (neg2 b7) (neg2 b60)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b20 : v 20 := u4x2 h.g4.c821 b18 (neg2 b63) (neg2 b65)
  have b12 : ¬ v 12 := u3x1 (d1805 v h) (neg2 b20) (neg2 b15)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b92 : ¬ v 92 := u3x0 h.g8.c1440 (neg2 b65) b18
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b59 : v 59 := u5x0 (d3501 v h) (neg2 b49) (neg2 b89) (neg2 b7) (neg2 b60)
  have b8 : v 8 := u3x0 (d3479 v h) (neg2 b59) b92
  have b5 : ¬ v 5 := u12x0 (d3502 v h) (neg2 b8) (neg2 b49) b33 b12 (neg2 b91) (neg2 b89) b69 b75 b66 (neg2 b7) (neg2 b48)
  have b62 : ¬ v 62 := u3x1 (d1841 v h) b5 (neg2 b60)
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b77 : v 77 := u5x1 (d3463 v h) (neg2 b49) (neg2 b91) (neg2 b13) (neg2 b7)
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8)
  have b45 : v 45 := u3x2 h.g7.c1418 (neg2 b89) (neg2 b77)
  have b6 : v 6 := u3x2 (d1860 v h) b14 (neg2 b59)
  have b32 : ¬ v 32 := u6x0 (d3159 v h) (neg2 b6) b62 (neg2 b89) b33 (neg2 b8)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b71 : ¬ v 71 := u6x0 (d3286 v h) (neg2 b45) (neg2 b89) b32 b66 (neg2 b48)
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d3504 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 59 ∨ v 33 ∨ ¬ v 91 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b34 : v 34 := u4x1 (d3496 v h) b32 (neg2 b91) (neg2 b63)
  have b30 : v 30 := u4x0 (d2290 v h) b33 b70 b59
  exact u4x4 h.g1.c304 (neg2 b16) (neg2 b20) (neg2 b30) (neg2 b34)

theorem d3505 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 89 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b33 : ¬ v 33 := u4x0 (d3499 v h) (neg2 b89) (neg2 b7) (neg2 b60)
  have b63 : v 63 := u3x0 (d3488 v h) (neg2 b7) (neg2 b60)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b20 : v 20 := u4x2 h.g4.c821 b18 (neg2 b63) (neg2 b65)
  have b12 : ¬ v 12 := u3x1 (d1805 v h) (neg2 b20) (neg2 b15)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b92 : ¬ v 92 := u3x0 h.g8.c1440 (neg2 b65) b18
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b64 : ¬ v 64 := u4x2 h.g4.c809 b18 b66 (neg2 b65)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b5 : ¬ v 5 := u9x0 (d3500 v h) b59 b33 b12 (neg2 b91) b64 (neg2 b89) b69 (neg2 b7)
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b32 : v 32 := u6x0 (d3504 v h) b59 b33 (neg2 b91) (neg2 b20) (neg2 b63)
  have b30 : ¬ v 30 := u3x2 (d1779 v h) (neg2 b7) (neg2 b32)
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b7) (neg2 b13) (neg2 b32)
  exact u4x4 h.g5.c960 b30 b33 b59 b35

theorem d3506 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 8 ∨ v 49 ∨ v 33 ∨ ¬ v 89 ∨ ¬ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b20 : v 20 := u4x2 h.g4.c821 b18 (neg2 b63) (neg2 b65)
  have b12 : ¬ v 12 := u3x1 (d1805 v h) (neg2 b20) (neg2 b15)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b92 : ¬ v 92 := u3x0 h.g8.c1440 (neg2 b65) b18
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b64 : ¬ v 64 := u4x2 h.g4.c809 b18 b66 (neg2 b65)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b61 : ¬ v 61 := u5x0 (d3490 v h) (neg2 b5) b12 (neg2 b89) (neg2 b7)
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b32 : ¬ v 32 := u6x0 (d3141 v h) b61 b6 (neg2 b7) (neg2 b5) b33
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b45 : ¬ v 45 := u6x1 (d3286 v h) (neg2 b71) (neg2 b89) b32 b66 (neg2 b48)
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b47 : v 47 := u4x1 h.g6.c1203 b45 b64 b49
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b39 : ¬ v 39 := u8x0 (d3211 v h) (neg2 b47) (neg2 b46) b61 (neg2 b89) (neg2 b5) (neg2 b7) b72
  have b73 : ¬ v 73 := u3x1 h.g8.c1434 (neg2 b91) b39
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b38 : v 38 := u3x2 h.g7.c1417 (neg2 b89) (neg2 b74)
  have b41 : v 41 := u4x2 h.g6.c1109 b39 b66 (neg2 b74)
  exact u6x6 (d3212 v h) b32 (neg2 b41) (neg2 b38) (neg2 b91) (neg2 b89) (neg2 b63)

theorem d3507 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 32 ∨ ¬ v 91 ∨ ¬ v 89 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b73 : ¬ v 73 := u3x1 h.g8.c1434 (neg2 b91) b39
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b38 : v 38 := u3x2 h.g7.c1417 (neg2 b89) (neg2 b74)
  have b41 : v 41 := u4x2 h.g6.c1109 b39 b66 (neg2 b74)
  exact u6x6 (d3212 v h) b32 (neg2 b41) (neg2 b38) (neg2 b91) (neg2 b89) (neg2 b63)

theorem d3508 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b63 : v 63 := u3x0 (d3488 v h) (neg2 b7) (neg2 b60)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b92 : ¬ v 92 := u3x0 h.g8.c1440 (neg2 b65) b18
  have b64 : ¬ v 64 := u4x2 h.g4.c809 b18 b66 (neg2 b65)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b33 : ¬ v 33 := u4x0 (d3499 v h) (neg2 b89) (neg2 b7) (neg2 b60)
  have b49 : ¬ v 49 := u4x0 (d3503 v h) (neg2 b89) (neg2 b7) (neg2 b60)
  have b59 : v 59 := u4x0 (d3505 v h) (neg2 b89) (neg2 b7) (neg2 b60)
  have b8 : v 8 := u3x0 (d3479 v h) (neg2 b59) b92
  have b5 : ¬ v 5 := u8x0 (d3506 v h) (neg2 b8) b49 b33 (neg2 b89) (neg2 b63) (neg2 b7) (neg2 b48)
  have b62 : ¬ v 62 := u3x1 (d1841 v h) b5 (neg2 b60)
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8)
  have b6 : v 6 := u3x2 (d1860 v h) b14 (neg2 b59)
  have b32 : ¬ v 32 := u6x0 (d3159 v h) (neg2 b6) b62 (neg2 b89) b33 (neg2 b8)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b45 : ¬ v 45 := u6x1 (d3286 v h) (neg2 b71) (neg2 b89) b32 b66 (neg2 b48)
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b47 : v 47 := u4x1 h.g6.c1203 b45 b64 b49
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b39 : v 39 := u5x0 (d3507 v h) b32 (neg2 b91) (neg2 b89) (neg2 b63)
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b7) (neg2 b13) (neg2 b39)
  have b41 : ¬ v 41 := u4x1 h.g3.c542 (neg2 b39) (neg2 b46) (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g3.c541 (neg2 b39) (neg2 b46) (neg2 b47)
  have b38 : ¬ v 38 := u4x2 h.g0.c222 (neg2 b6) (neg2 b8) (neg2 b39)
  exact u4x4 h.g6.c1101 b38 b40 b41 b42

theorem d3509 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 47 ∨ ¬ v 49 ∨ v 65 ∨ v 59 ∨ v 18 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b76 : ¬ v 76 := u4x2 h.g6.c1204 b45 b47 b65
  have b64 : v 64 := u4x2 h.g6.c1201 b45 b47 b65
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b21 : v 21 := u4x3 h.g4.c819 b18 (neg2 b63) (neg2 b64)
  have b44 : v 44 := u4x0 h.g6.c1175 b47 b59 (neg2 b77)
  exact u4x4 h.g1.c347 (neg2 b16) (neg2 b21) (neg2 b44) (neg2 b49)

theorem d3510 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 49 ∨ ¬ v 92 ∨ ¬ v 5 ∨ v 59 ∨ ¬ v 33 ∨ v 89 ∨ ¬ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b35 : v 35 := u4x1 (d2932 v h) b32 (neg2 b92) (neg2 b63)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b47 : ¬ v 47 := u6x0 (d3424 v h) (neg2 b49) b32 (neg2 b33) b66 (neg2 b48)
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b45 : v 45 := u7x0 (d3509 v h) b47 (neg2 b49) b65 b59 b18 (neg2 b63)
  have b11 : ¬ v 11 := u4x1 h.g0.c119 (neg2 b5) (neg2 b45) (neg2 b48)
  have b61 : v 61 := u6x2 (d2378 v h) (neg2 b45) b47 (neg2 b92) (neg2 b7) (neg2 b5)
  have b13 : ¬ v 13 := u4x1 h.g0.c120 (neg2 b5) (neg2 b45) (neg2 b49)
  have b31 : ¬ v 31 := u4x0 h.g2.c498 (neg2 b35) (neg2 b45) (neg2 b49)
  have b8 : v 8 := u3x2 h.g8.c1439 (neg2 b92) (neg2 b61)
  have b6 : ¬ v 6 := u4x1 (d2561 v h) b13 (neg2 b8) b11
  have b88 : ¬ v 88 := u3x0 h.g7.c1408 (neg2 b70) b31
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  exact u3x3 h.g7.c1395 b87 b88 b89

theorem d3511 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ v 31 ∨ ¬ v 49 ∨ ¬ v 92 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 89 ∨ ¬ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b8 : v 8 := u8x7 (d2938 v h) (neg2 b92) b31 (neg2 b49) (neg2 b63) (neg2 b47) (neg2 b7) (neg2 b5)
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b88 : ¬ v 88 := u9x3 (d3218 v h) (neg2 b49) (neg2 b33) (neg2 b47) (neg2 b5) b6 (neg2 b7) (neg2 b63) (neg2 b8)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  exact u3x3 h.g7.c1395 b87 b88 b89

theorem d3512 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 92 ∨ ¬ v 5 ∨ v 59 ∨ ¬ v 33 ∨ v 89 ∨ ¬ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b32 : v 32 := u10x0 (d3510 v h) (neg2 b49) (neg2 b92) (neg2 b5) b59 (neg2 b33) b89 (neg2 b63) (neg2 b7) (neg2 b48)
  have b31 : ¬ v 31 := u4x2 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b32)
  have b47 : ¬ v 47 := u9x0 (d3511 v h) b31 (neg2 b49) (neg2 b92) (neg2 b5) (neg2 b33) b89 (neg2 b63) (neg2 b7)
  have b45 : v 45 := u7x0 (d3509 v h) b47 (neg2 b49) b65 b59 b18 (neg2 b63)
  have b11 : ¬ v 11 := u4x1 h.g0.c119 (neg2 b5) (neg2 b45) (neg2 b48)
  have b61 : v 61 := u6x2 (d2378 v h) (neg2 b45) b47 (neg2 b92) (neg2 b7) (neg2 b5)
  have b13 : ¬ v 13 := u4x1 h.g0.c120 (neg2 b5) (neg2 b45) (neg2 b49)
  have b8 : v 8 := u3x2 h.g8.c1439 (neg2 b92) (neg2 b61)
  have b12 : v 12 := u5x3 (d2308 v h) (neg2 b61) (neg2 b5) (neg2 b7) (neg2 b92)
  have b6 : ¬ v 6 := u4x1 (d2561 v h) b13 (neg2 b8) b11
  have b53 : ¬ v 53 := u10x1 (d2425 v h) (neg2 b8) b6 (neg2 b12) (neg2 b45) b66 (neg2 b5) b65 (neg2 b7) (neg2 b92)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : ¬ v 88 := u7x3 (d2433 v h) b53 b18 (neg2 b63) (neg2 b49) (neg2 b45) (neg2 b92)
  exact u3x3 h.g7.c1395 b87 b88 b89

theorem d3513 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 5 ∨ v 59 ∨ ¬ v 33 ∨ v 89 ∨ ¬ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b49 : ¬ v 49 := u9x0 (d3512 v h) (neg2 b92) (neg2 b5) b59 (neg2 b33) b89 (neg2 b63) (neg2 b7) (neg2 b48)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b44 : ¬ v 44 := u3x0 (d1791 v h) (neg2 b7) (neg2 b46)
  have b47 : v 47 := u4x1 h.g6.c1176 b44 b59 b49
  have b8 : v 8 := u7x6 (d2948 v h) (neg2 b92) (neg2 b46) (neg2 b63) (neg2 b47) (neg2 b7) (neg2 b5)
  have b12 : ¬ v 12 := u6x0 (d2452 v h) b49 (neg2 b48) (neg2 b92) b66 (neg2 b8)
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  exact u3x3 (d1861 v h) b12 b65 b6

theorem d3514 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 47 ∨ v 8 ∨ v 59 ∨ ¬ v 63 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b44 : ¬ v 44 := u4x2 h.g1.c346 (neg2 b16) (neg2 b20) (neg2 b48)
  have b12 : ¬ v 12 := u3x1 (d1805 v h) (neg2 b20) (neg2 b15)
  have b61 : v 61 := u4x3 h.g6.c1174 b44 b47 b59
  exact u3x3 (d1871 v h) (neg2 b61) b12 b8

theorem d3515 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 49 ∨ v 8 ∨ ¬ v 6 ∨ v 59 ∨ v 18 ∨ ¬ v 63 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b20 : ¬ v 20 := u6x0 (d3514 v h) b47 b8 b59 (neg2 b63) (neg2 b48)
  have b21 : v 21 := u4x3 h.g4.c822 b18 (neg2 b63) b20
  have b65 : ¬ v 65 := u4x3 h.g4.c821 b18 (neg2 b63) b20
  have b14 : ¬ v 14 := u3x1 (d1806 v h) (neg2 b21) (neg2 b15)
  have b45 : v 45 := u7x0 (d3509 v h) b47 (neg2 b49) b65 b59 b18 (neg2 b63)
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  exact u4x4 h.g1.c245 (neg2 b6) (neg2 b12) (neg2 b45) (neg2 b48)

theorem d3516 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 47 ∨ ¬ v 49 ∨ v 8 ∨ ¬ v 91 ∨ v 59 ∨ ¬ v 33 ∨ v 66 ∨ ¬ v 16 ∨ ¬ v 15 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b32 : v 32 := u6x2 (d3424 v h) (neg2 b47) (neg2 b49) (neg2 b33) b66 (neg2 b48)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b12 : ¬ v 12 := u3x1 (d1805 v h) (neg2 b20) (neg2 b15)
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  have b39 : ¬ v 39 := u6x0 (d2922 v h) (neg2 b33) b61 (neg2 b32) b59 (neg2 b7)
  have b73 : ¬ v 73 := u3x1 h.g8.c1434 (neg2 b91) b39
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b41 : v 41 := u4x2 h.g6.c1109 b39 b66 (neg2 b74)
  have b42 : ¬ v 42 := u4x1 h.g3.c546 (neg2 b41) (neg2 b48) (neg2 b49)
  have b40 : ¬ v 40 := u4x0 h.g3.c544 (neg2 b41) (neg2 b47) (neg2 b48)
  have b37 : ¬ v 37 := u4x2 h.g1.c325 (neg2 b16) (neg2 b20) (neg2 b41)
  exact u4x4 h.g5.c1068 b37 b40 b59 b42

theorem d3518 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 12 ∨ ¬ v 47 ∨ ¬ v 49 ∨ ¬ v 6 ∨ v 64 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b42 : ¬ v 42 := u4x1 h.g3.c546 (neg2 b41) (neg2 b48) (neg2 b49)
  have b38 : ¬ v 38 := u4x2 h.g0.c224 (neg2 b6) (neg2 b12) (neg2 b41)
  have b40 : ¬ v 40 := u4x0 h.g3.c544 (neg2 b41) (neg2 b47) (neg2 b48)
  exact u4x4 h.g6.c1095 b38 b40 b64 b42

theorem d3519 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 41 ∨ ¬ v 91 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b73 : ¬ v 73 := u3x1 h.g8.c1434 (neg2 b91) b39
  have b74 : ¬ v 74 := u4x3 h.g6.c1109 b39 b66 b41
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d3520 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 6 ∨ ¬ v 91 ∨ ¬ v 5 ∨ v 59 ∨ ¬ v 33 ∨ ¬ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b64 : ¬ v 64 := u3x1 h.g8.c1432 (neg2 b91) b18
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b47 : v 47 := u8x0 (d3515 v h) (neg2 b49) b8 (neg2 b6) b59 b18 (neg2 b63) (neg2 b48)
  have b32 : v 32 := u6x2 (d3424 v h) (neg2 b47) (neg2 b49) (neg2 b33) b66 (neg2 b48)
  have b20 : ¬ v 20 := u12x0 (d3516 v h) (neg2 b47) (neg2 b49) b8 (neg2 b91) b59 (neg2 b33) b66 (neg2 b16) (neg2 b15) (neg2 b7) (neg2 b48)
  have b21 : v 21 := u4x3 h.g4.c822 b18 (neg2 b63) b20
  have b65 : ¬ v 65 := u4x3 h.g4.c821 b18 (neg2 b63) b20
  have b14 : ¬ v 14 := u3x1 (d1806 v h) (neg2 b21) (neg2 b15)
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b41 : ¬ v 41 := u7x0 (d3518 v h) (neg2 b12) (neg2 b47) (neg2 b49) (neg2 b6) b64 (neg2 b48)
  have b39 : v 39 := u4x0 (d3519 v h) b41 (neg2 b91) (neg2 b63)
  have b38 : ¬ v 38 := u4x2 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b39)
  have b40 : ¬ v 40 := u4x3 h.g2.c478 (neg2 b32) (neg2 b33) (neg2 b39)
  exact u4x4 h.g6.c1093 b38 b40 b64 b65

theorem d3521 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 49 ∨ v 64 ∨ ¬ v 5 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b45 : v 45 := u4x0 h.g6.c1203 b47 b64 b49
  exact u3x3 (d1790 v h) (neg2 b44) (neg2 b5) (neg2 b45)

theorem d3522 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 47 ∨ v 8 ∨ ¬ v 91 ∨ v 59 ∨ ¬ v 33 ∨ ¬ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b32 : v 32 := u4x0 (d3496 v h) b34 (neg2 b91) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b12 : ¬ v 12 := u3x1 (d1805 v h) (neg2 b20) (neg2 b15)
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  have b39 : ¬ v 39 := u6x0 (d2922 v h) (neg2 b33) b61 (neg2 b32) b59 (neg2 b7)
  have b73 : ¬ v 73 := u3x1 h.g8.c1434 (neg2 b91) b39
  have b41 : v 41 := u4x1 (d3519 v h) b39 (neg2 b91) (neg2 b63)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b40 : ¬ v 40 := u4x0 h.g3.c544 (neg2 b41) (neg2 b47) (neg2 b48)
  have b37 : ¬ v 37 := u4x2 h.g1.c325 (neg2 b16) (neg2 b20) (neg2 b41)
  exact u4x4 h.g5.c1067 b37 b40 b59 (neg2 b74)

theorem d3524 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 12 ∨ ¬ v 47 ∨ ¬ v 6 ∨ v 64 ∨ ¬ v 91 ∨ ¬ v 63 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b73 : ¬ v 73 := u3x1 h.g8.c1434 (neg2 b91) b39
  have b41 : v 41 := u4x1 (d3519 v h) b39 (neg2 b91) (neg2 b63)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b38 : ¬ v 38 := u4x2 h.g0.c224 (neg2 b6) (neg2 b12) (neg2 b41)
  have b40 : ¬ v 40 := u4x0 h.g3.c544 (neg2 b41) (neg2 b47) (neg2 b48)
  exact u4x4 h.g6.c1094 b38 b40 b64 (neg2 b74)

theorem d3525 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 59 ∨ ¬ v 33 ∨ v 89 ∨ ¬ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b92 : ¬ v 92 := u8x0 (d3513 v h) (neg2 b5) b59 (neg2 b33) b89 (neg2 b63) (neg2 b7) (neg2 b48)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b64 : ¬ v 64 := u3x1 h.g8.c1432 (neg2 b91) b18
  have b88 : ¬ v 88 := u2x0 h.g7.c1404 b64
  have b87 : v 87 := u3x0 h.g7.c1395 b88 b89
  have b6 : v 6 := u2x1 (d1886 v h) (neg2 b87)
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b49 : ¬ v 49 := u9x0 (d3520 v h) (neg2 b6) (neg2 b91) (neg2 b5) b59 (neg2 b33) (neg2 b63) (neg2 b7) (neg2 b48)
  have b47 : v 47 := u5x0 (d3521 v h) b49 b64 (neg2 b5) b59
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b32 : v 32 := u4x0 (d3496 v h) b34 (neg2 b91) (neg2 b63)
  have b20 : ¬ v 20 := u9x0 (d3522 v h) (neg2 b47) b8 (neg2 b91) b59 (neg2 b33) (neg2 b63) (neg2 b7) (neg2 b48)
  have b21 : v 21 := u4x3 h.g4.c822 b18 (neg2 b63) b20
  have b65 : ¬ v 65 := u4x3 h.g4.c821 b18 (neg2 b63) b20
  have b14 : ¬ v 14 := u3x1 (d1806 v h) (neg2 b21) (neg2 b15)
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b39 : v 39 := u8x0 (d3524 v h) (neg2 b12) (neg2 b47) (neg2 b6) b64 (neg2 b91) (neg2 b63) (neg2 b48)
  have b38 : ¬ v 38 := u4x2 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b39)
  have b40 : ¬ v 40 := u4x3 h.g2.c478 (neg2 b32) (neg2 b33) (neg2 b39)
  exact u4x4 h.g6.c1093 b38 b40 b64 b65

theorem d3526 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 89 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b87 : ¬ v 87 := u2x0 (d1885 v h) b5
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  exact u3x3 h.g7.c1395 b87 b88 b89

theorem d3527 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 49 ∨ ¬ v 33 ∨ ¬ v 5 ∨ v 89 ∨ ¬ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b59 : v 59 := u7x1 (d3525 v h) (neg2 b5) (neg2 b33) b89 (neg2 b63) (neg2 b7) (neg2 b48)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b6 : v 6 := u3x2 (d1858 v h) b65 (neg2 b59)
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b45 : ¬ v 45 := u4x2 h.g1.c246 (neg2 b6) (neg2 b14) (neg2 b49)
  have b21 : ¬ v 21 := u3x0 (d1806 v h) (neg2 b14) (neg2 b15)
  have b64 : ¬ v 64 := u4x2 h.g4.c810 b18 b66 b21
  have b47 : v 47 := u4x1 h.g6.c1201 b45 b64 b65
  have b32 : v 32 := u6x2 (d3424 v h) (neg2 b47) (neg2 b49) (neg2 b33) b66 (neg2 b48)
  have b31 : v 31 := u9x1 (d3511 v h) (neg2 b47) (neg2 b49) (neg2 b92) (neg2 b5) (neg2 b33) b89 (neg2 b63) (neg2 b7)
  exact u4x4 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31) (neg2 b32)

theorem d3528 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ ¬ v 59 ∨ ¬ v 5 ∨ v 89 ∨ v 90 ∨ v 18 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b8 : v 8 := u3x0 (d3479 v h) (neg2 b59) b92
  have b64 : ¬ v 64 := u3x1 h.g8.c1432 (neg2 b91) b18
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b88 : ¬ v 88 := u2x0 h.g7.c1404 b64
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  exact u3x3 h.g7.c1395 b87 b88 b89

theorem d3529 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 5 ∨ v 89 ∨ ¬ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b59 : v 59 := u7x1 (d3525 v h) (neg2 b5) (neg2 b33) b89 (neg2 b63) (neg2 b7) (neg2 b48)
  have b92 : v 92 := u7x0 (d3528 v h) (neg2 b59) (neg2 b5) b89 b90 b18 (neg2 b7)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b49 : ¬ v 49 := u8x1 (d3527 v h) (neg2 b92) (neg2 b33) (neg2 b5) b89 (neg2 b63) (neg2 b7) (neg2 b48)
  have b6 : v 6 := u3x2 (d1858 v h) b65 (neg2 b59)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b45 : ¬ v 45 := u4x2 h.g0.c117 (neg2 b5) (neg2 b7) (neg2 b46)
  have b47 : ¬ v 47 := u7x3 (d2948 v h) (neg2 b92) (neg2 b46) (neg2 b63) (neg2 b7) (neg2 b5) b8
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b64 : v 64 := u4x2 h.g6.c1203 b45 b47 b49
  have b21 : ¬ v 21 := u3x0 (d1806 v h) (neg2 b14) (neg2 b15)
  exact u4x4 h.g4.c819 b18 (neg2 b63) (neg2 b64) b21

theorem d3530 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 92 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 5 ∨ v 89 ∨ ¬ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b33 : ¬ v 33 := u6x0 (d3529 v h) (neg2 b5) b89 (neg2 b63) (neg2 b7) (neg2 b48)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b64 : v 64 := u3x1 (d1855 v h) b65 b6
  have b12 : v 12 := u3x0 (d1861 v h) b65 b6
  have b32 : ¬ v 32 := u6x0 (d3315 v h) b33 b6 (neg2 b5) b87 (neg2 b7)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b21 : v 21 := u4x3 h.g4.c819 b18 (neg2 b63) (neg2 b64)
  have b35 : v 35 := u5x0 (d3082 v h) b32 (neg2 b12) b66 (neg2 b92)
  have b61 : v 61 := u9x0 (d3222 v h) b33 (neg2 b92) (neg2 b21) b59 (neg2 b5) b6 (neg2 b7) (neg2 b63)
  have b34 : ¬ v 34 := u4x0 h.g2.c504 (neg2 b35) (neg2 b48) (neg2 b49)
  have b8 : v 8 := u3x2 h.g8.c1439 (neg2 b92) (neg2 b61)
  have b31 : v 31 := u4x0 h.g5.c991 b33 b34 b65
  have b47 : ¬ v 47 := u10x3 (d3223 v h) b32 (neg2 b49) b33 (neg2 b12) (neg2 b88) (neg2 b5) (neg2 b7) (neg2 b63) (neg2 b8)
  have b45 : ¬ v 45 := u4x2 h.g2.c498 (neg2 b31) (neg2 b35) (neg2 b49)
  exact u7x7 (d3509 v h) b45 b47 (neg2 b49) b65 b59 b18 (neg2 b63)

theorem d3531 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 5 ∨ v 89 ∨ ¬ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b33 : ¬ v 33 := u6x0 (d3529 v h) (neg2 b5) b89 (neg2 b63) (neg2 b7) (neg2 b48)
  have b6 : v 6 := u9x0 (d3530 v h) (neg2 b92) (neg2 b49) b59 (neg2 b5) b89 (neg2 b63) (neg2 b7) (neg2 b48)
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b31 : v 31 := u6x2 (d2935 v h) b33 (neg2 b92) (neg2 b63) (neg2 b7) b8
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  exact u3x3 (d1778 v h) (neg2 b31) (neg2 b5) (neg2 b30)

theorem d3532 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 59 ∨ v 33 ∨ ¬ v 5 ∨ v 89 ∨ ¬ v 63 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b64 : ¬ v 64 := u3x1 h.g8.c1432 (neg2 b91) b18
  have b88 : ¬ v 88 := u2x0 h.g7.c1404 b64
  have b70 : v 70 := u6x0 (d2951 v h) b33 b64 b59 b69 (neg2 b5)
  have b87 : v 87 := u3x0 h.g7.c1395 b88 b89
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b6 : v 6 := u2x1 (d1886 v h) (neg2 b87)
  have b30 : ¬ v 30 := u3x2 (d1779 v h) (neg2 b7) (neg2 b32)
  have b31 : ¬ v 31 := u4x2 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b32)
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b61 : v 61 := u4x3 h.g5.c958 b30 b33 b59
  have b65 : v 65 := u4x3 h.g5.c988 b31 b33 (neg2 b70)
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b20 : v 20 := u4x2 h.g4.c821 b18 (neg2 b63) (neg2 b65)
  exact u3x3 (d1805 v h) (neg2 b20) (neg2 b12) (neg2 b15)

theorem d3533 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 5 ∨ v 89 ∨ ¬ v 63 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : ¬ v 33 := u6x0 (d3529 v h) (neg2 b5) b89 (neg2 b63) (neg2 b7) (neg2 b48)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b91 : ¬ v 91 := u7x0 (d3532 v h) b59 b33 (neg2 b5) b89 (neg2 b63) (neg2 b7)
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b49 : ¬ v 49 := u8x1 (d3531 v h) (neg2 b92) b59 (neg2 b5) b89 (neg2 b63) (neg2 b7) (neg2 b48)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b44 : ¬ v 44 := u3x0 (d1791 v h) (neg2 b7) (neg2 b46)
  have b47 : v 47 := u4x1 h.g6.c1176 b44 b59 b49
  have b8 : v 8 := u7x6 (d2948 v h) (neg2 b92) (neg2 b46) (neg2 b63) (neg2 b47) (neg2 b7) (neg2 b5)
  have b12 : ¬ v 12 := u6x0 (d2452 v h) b49 (neg2 b48) (neg2 b92) b66 (neg2 b8)
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  exact u3x3 (d1861 v h) b12 b65 b6

theorem d3534 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b63 : v 63 := u3x0 (d3488 v h) (neg2 b7) (neg2 b60)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b89 : ¬ v 89 := u3x0 (d3508 v h) (neg2 b7) (neg2 b60)
  have b5 : v 5 := u3x0 (d3526 v h) b89 (neg2 b60)
  have b33 : ¬ v 33 := u6x0 (d3529 v h) (neg2 b5) b89 (neg2 b63) (neg2 b7) (neg2 b48)
  have b59 : v 59 := u6x0 (d3533 v h) (neg2 b5) b89 (neg2 b63) (neg2 b7) (neg2 b48)
  have b92 : v 92 := u7x0 (d3528 v h) (neg2 b59) (neg2 b5) b89 b90 b18 (neg2 b7)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b6 : v 6 := u3x2 (d1858 v h) b65 (neg2 b59)
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b31 : v 31 := u6x2 (d2935 v h) b33 (neg2 b92) (neg2 b63) (neg2 b7) b8
  have b32 : ¬ v 32 := u4x3 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31)
  have b35 : ¬ v 35 := u4x3 h.g0.c204 (neg2 b6) (neg2 b14) (neg2 b31)
  exact u4x4 (d2932 v h) b32 b35 (neg2 b92) (neg2 b63)

theorem d3535 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 45 ∨ ¬ v 49 ∨ v 71 ∨ v 31 ∨ v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b70 : ¬ v 70 := u8x0 (d2741 v h) (neg2 b13) b6 (neg2 b48) b59 b31 (neg2 b49) b63
  have b47 : v 47 := u6x3 (d1517 v h) b59 b45 b6 b87 b44
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  exact u4x4 h.g5.c984 b31 (neg2 b69) b34 b35

theorem d3536 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 14 ∨ ¬ v 6 ∨ ¬ v 49 ∨ v 31 ∨ ¬ v 89 ∨ v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b47 : v 47 := u4x1 h.g6.c1174 b44 b59 b61
  have b34 : ¬ v 34 := u7x0 (d3358 v h) (neg2 b12) (neg2 b89) (neg2 b49) (neg2 b6) b63 (neg2 b48)
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  exact u4x4 h.g5.c975 b31 b63 b34 b35

theorem d3537 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 89 ∨ ¬ v 5 ∨ v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b68 : v 68 := u3x1 (d1849 v h) (neg2 b60) b7
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b26 : v 26 := u4x1 h.g4.c878 b23 b59 (neg2 b68)
  have b31 : ¬ v 31 := u4x2 h.g1.c391 (neg2 b24) (neg2 b26) (neg2 b33)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b66 : ¬ v 66 := u2x0 (d1880 v h) b23
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b45 : ¬ v 45 := u4x2 h.g0.c120 (neg2 b5) (neg2 b13) (neg2 b49)
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b6 : v 6 := u9x0 (d3535 v h) b45 (neg2 b49) b71 b31 b59 (neg2 b33) b63 (neg2 b60)
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b8 : v 8 := u10x0 (d3536 v h) b14 (neg2 b6) (neg2 b49) b31 (neg2 b89) b59 (neg2 b33) b63 (neg2 b60)
  have b47 : ¬ v 47 := u10x1 (d3132 v h) (neg2 b49) (neg2 b6) (neg2 b89) b66 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8)
  have b74 : ¬ v 74 := u5x0 (d1946 v h) (neg2 b92) (neg2 b89) (neg2 b8) (neg2 b6)
  have b43 : v 43 := u4x0 (d1645 v h) b47 b77 b62
  have b35 : v 35 := u13x0 (d3130 v h) (neg2 b49) (neg2 b43) b7 (neg2 b6) (neg2 b89) (neg2 b65) b66 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8)
  have b72 : v 72 := u12x0 (d3125 v h) (neg2 b35) (neg2 b43) (neg2 b49) b74 (neg2 b6) b66 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8)
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b38 : ¬ v 38 := u3x0 (d1820 v h) (neg2 b36) (neg2 b6)
  have b42 : ¬ v 42 := u4x1 h.g3.c531 (neg2 b36) (neg2 b43) (neg2 b49)
  have b41 : ¬ v 41 := u4x1 h.g3.c530 (neg2 b36) (neg2 b43) (neg2 b48)
  exact u4x4 h.g5.c1092 b38 (neg2 b72) b41 b42

theorem d3538 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 54 ∨ v 12 ∨ v 78 ∨ ¬ v 26 ∨ ¬ v 24 ∨ ¬ v 89 ∨ ¬ v 5 ∨ v 59 ∨ v 63 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b14 : v 14 := u4x3 h.g4.c705 b6 b63 b12
  have b52 : ¬ v 52 := u6x0 (d2292 v h) (neg2 b26) b61 (neg2 b24) (neg2 b5) b59
  exact u7x7 (d2996 v h) b52 b54 b78 (neg2 b14) (neg2 b89) b63 b62

theorem d3539 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 5 ∨ v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b68 : v 68 := u3x1 (d1849 v h) (neg2 b60) b7
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b66 : ¬ v 66 := u2x0 (d1880 v h) b23
  have b26 : v 26 := u4x1 h.g4.c878 b23 b59 (neg2 b68)
  have b31 : ¬ v 31 := u4x2 h.g1.c391 (neg2 b24) (neg2 b26) (neg2 b33)
  have b49 : ¬ v 49 := u7x0 (d3537 v h) (neg2 b89) (neg2 b5) b59 (neg2 b33) b63 (neg2 b60)
  have b45 : ¬ v 45 := u6x1 (d2679 v h) (neg2 b68) b49 (neg2 b89) b59 (neg2 b5)
  have b64 : v 64 := u4x2 h.g6.c1185 b45 b63 b49
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b54 : ¬ v 54 := u8x0 (d2852 v h) (neg2 b19) b78 (neg2 b35) b66 (neg2 b18) (neg2 b92) (neg2 b33)
  have b6 : v 6 := u11x0 (d3538 v h) b54 b12 b78 (neg2 b26) (neg2 b24) (neg2 b89) (neg2 b5) b59 b63 b62
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b8 : v 8 := u3x2 (d1872 v h) b14 b12
  have b74 : ¬ v 74 := u5x0 (d1946 v h) (neg2 b92) (neg2 b89) (neg2 b8) (neg2 b6)
  have b50 : v 50 := u8x0 (d3115 v h) b54 (neg2 b6) (neg2 b89) b7 b62 (neg2 b92) (neg2 b8)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b42 : v 42 := u8x0 (d3122 v h) (neg2 b73) b72 (neg2 b6) b66 (neg2 b92) b63 (neg2 b8)
  have b56 : v 56 := u5x1 (d2415 v h) b53 b78 b66 (neg2 b92)
  have b40 : ¬ v 40 := u4x2 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b42)
  have b36 : ¬ v 36 := u4x0 h.g3.c552 (neg2 b42) (neg2 b50) (neg2 b56)
  exact u4x4 h.g5.c1042 b36 b40 (neg2 b73) b62

theorem d3540 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 12 ∨ v 54 ∨ ¬ v 66 ∨ v 45 ∨ v 44 ∨ v 89 ∨ ¬ v 5 ∨ v 59 ∨ v 87 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b46 : v 46 := u3x2 h.g8.c1443 (neg2 b92) (neg2 b77)
  have b65 : v 65 := u3x1 (d1861 v h) b12 b6
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b80 : v 80 := u6x1 (d2380 v h) (neg2 b66) b89 b61 (neg2 b5) b54
  have b51 : v 51 := u4x0 h.g6.c1282 b54 b59 b61
  have b16 : v 16 := u9x3 (d1530 v h) b59 b6 b45 (neg2 b46) b44 (neg2 b65) b87 (neg2 b18)
  have b53 : v 53 := u3x2 h.g8.c1444 (neg2 b92) (neg2 b80)
  exact u4x4 h.g1.c365 (neg2 b16) (neg2 b18) (neg2 b51) (neg2 b53)

theorem d3541 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 8 ∨ ¬ v 47 ∨ ¬ v 46 ∨ ¬ v 49 ∨ ¬ v 64 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b21 : ¬ v 21 := u4x1 h.g1.c354 (neg2 b18) (neg2 b46) (neg2 b49)
  have b19 : ¬ v 19 := u4x1 h.g1.c352 (neg2 b18) (neg2 b46) (neg2 b47)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  exact u4x4 h.g4.c774 b15 b19 (neg2 b64) b21

theorem d3543 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 72 ∨ ¬ v 31 ∨ ¬ v 88 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b38 : v 38 := u3x2 h.g7.c1409 (neg2 b88) (neg2 b73)
  have b42 : v 42 := u6x0 (d2969 v h) (neg2 b73) b39 (neg2 b31) (neg2 b33) b63
  exact u4x4 h.g0.c99 (neg2 b5) (neg2 b13) (neg2 b38) (neg2 b42)

theorem d3544 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 5 ∨ v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u6x0 (d3539 v h) (neg2 b5) b59 (neg2 b33) b63 (neg2 b60)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b45 : ¬ v 45 := u4x2 h.g0.c120 (neg2 b5) (neg2 b13) (neg2 b49)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b46 : v 46 := u3x2 h.g8.c1443 (neg2 b92) (neg2 b77)
  have b47 : v 47 := u4x1 h.g6.c1175 b44 b59 (neg2 b77)
  have b32 : ¬ v 32 := u4x0 h.g2.c499 (neg2 b33) (neg2 b46) (neg2 b47)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b66 : v 66 := u6x4 (d3424 v h) (neg2 b47) (neg2 b49) b32 (neg2 b33) (neg2 b48)
  have b31 : v 31 := u4x0 h.g5.c975 b63 b34 b35
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b54 : ¬ v 54 := u7x1 (d3404 v h) (neg2 b33) (neg2 b47) (neg2 b88) (neg2 b66) b63 (neg2 b48)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b28 : ¬ v 28 := u3x0 (d1776 v h) (neg2 b13) (neg2 b23)
  have b27 : v 27 := u4x2 h.g5.c903 b24 (neg2 b66) b28
  have b12 : ¬ v 12 := u3x2 (d1811 v h) (neg2 b27) (neg2 b22)
  have b6 : v 6 := u11x0 (d3540 v h) b12 b54 (neg2 b66) b45 b44 b89 (neg2 b5) b59 b87 (neg2 b92)
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b8 : v 8 := u7x0 (d2696 v h) b14 (neg2 b92) (neg2 b31) (neg2 b88) b59 (neg2 b5)
  have b18 : ¬ v 18 := u6x0 (d3541 v h) (neg2 b8) (neg2 b47) (neg2 b46) (neg2 b49) (neg2 b64)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b39 : v 39 := u8x0 (d3543 v h) b72 (neg2 b31) (neg2 b88) (neg2 b5) (neg2 b33) b63 (neg2 b60)
  have b38 : ¬ v 38 := u4x2 h.g0.c222 (neg2 b6) (neg2 b8) (neg2 b39)
  have b41 : ¬ v 41 := u4x1 h.g3.c542 (neg2 b39) (neg2 b46) (neg2 b48)
  exact u4x4 h.g5.c1081 b38 b63 b41 b65

theorem d3545 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 44 ∨ v 66 ∨ ¬ v 88 ∨ ¬ v 5 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b69 : v 69 := u7x5 (d2277 v h) b32 (neg2 b92) (neg2 b13) (neg2 b5) (neg2 b88) b66
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b35 : ¬ v 35 := u3x2 (d1782 v h) (neg2 b13) (neg2 b30)
  have b34 : ¬ v 34 := u4x1 h.g2.c493 (neg2 b30) (neg2 b44) (neg2 b48)
  exact u4x4 h.g5.c1011 b32 (neg2 b69) b34 b35

theorem d3546 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 32 ∨ ¬ v 44 ∨ v 66 ∨ v 49 ∨ ¬ v 64 ∨ ¬ v 33 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b8 : ¬ v 8 := u6x5 (d3136 v h) (neg2 b18) (neg2 b32) (neg2 b64) b62 (neg2 b33)
  have b19 : ¬ v 19 := u4x1 h.g1.c310 (neg2 b18) (neg2 b32) (neg2 b33)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b16 : v 16 := u4x0 h.g4.c799 b19 (neg2 b64) b61
  have b15 : v 15 := u4x0 h.g4.c772 b19 (neg2 b64) b62
  have b46 : ¬ v 46 := u4x3 h.g1.c344 (neg2 b16) (neg2 b18) (neg2 b44)
  have b43 : ¬ v 43 := u4x2 h.g1.c337 (neg2 b15) (neg2 b16) (neg2 b44)
  have b75 : v 75 := u5x1 (d3320 v h) b46 (neg2 b92) b49 b66
  exact u2x2 (d1877 v h) (neg2 b75) b43

theorem d3547 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b49 : ¬ v 49 := u6x0 (d3544 v h) (neg2 b5) b59 (neg2 b33) b63 (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u6x0 (d3539 v h) (neg2 b5) b59 (neg2 b33) b63 (neg2 b60)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b68 : v 68 := u3x1 (d1849 v h) (neg2 b60) b7
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b32 : v 32 := u6x0 (d3545 v h) (neg2 b44) b66 (neg2 b88) (neg2 b5) (neg2 b60)
  have b18 : ¬ v 18 := u8x0 (d3546 v h) (neg2 b32) (neg2 b44) b66 b49 (neg2 b64) (neg2 b33) (neg2 b60)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b12 : v 12 := u3x0 (d1861 v h) b65 b6
  have b43 : ¬ v 43 := u3x1 (d1829 v h) (neg2 b48) (neg2 b12)
  have b8 : ¬ v 8 := u6x5 (d2452 v h) (neg2 b12) b49 (neg2 b48) (neg2 b92) b66
  have b46 : v 46 := u5x0 (d1587 v h) b66 b49 (neg2 b12) (neg2 b92)
  have b34 : ¬ v 34 := u6x3 (d2325 v h) b47 b62 (neg2 b92) (neg2 b32) b43
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b31 : v 31 := u4x0 h.g5.c973 b63 b34 b65
  have b14 : v 14 := u7x1 (d2696 v h) b8 (neg2 b92) (neg2 b31) (neg2 b88) b59 (neg2 b5)
  have b24 : ¬ v 24 := u5x1 (d2638 v h) (neg2 b31) b59 (neg2 b5) b61
  have b38 : ¬ v 38 := u5x0 (d2653 v h) (neg2 b31) b61 b59 (neg2 b5)
  have b73 : ¬ v 73 := u6x0 (d3407 v h) (neg2 b31) (neg2 b33) (neg2 b88) b61 (neg2 b5)
  have b67 : ¬ v 67 := u4x2 h.g4.c890 b24 b63 (neg2 b68)
  have b41 : v 41 := u4x2 h.g5.c1081 b38 b63 b65
  have b39 : v 39 := u5x0 (d2929 v h) b73 (neg2 b92) (neg2 b14) b67
  exact u4x4 h.g3.c542 (neg2 b39) (neg2 b41) (neg2 b46) (neg2 b48)

theorem d3548 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 34 ∨ v 66 ∨ ¬ v 88 ∨ ¬ v 5 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b69 : v 69 := u7x5 (d2277 v h) b32 (neg2 b92) (neg2 b13) (neg2 b5) (neg2 b88) b66
  have b35 : v 35 := u4x3 h.g5.c1002 b32 b66 b34
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  exact u3x3 (d1782 v h) (neg2 b13) (neg2 b30) (neg2 b35)

theorem d3549 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 6 ∨ ¬ v 5 ∨ v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : ¬ v 49 := u6x0 (d3544 v h) (neg2 b5) b59 (neg2 b33) b63 (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u6x0 (d3539 v h) (neg2 b5) b59 (neg2 b33) b63 (neg2 b60)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b47 : v 47 := u8x0 (d3547 v h) b66 b6 (neg2 b5) b59 (neg2 b33) b63 (neg2 b60)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b32 : v 32 := u6x0 (d3548 v h) b34 b66 (neg2 b88) (neg2 b5) (neg2 b60)
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  have b12 : ¬ v 12 := u5x3 (d1587 v h) b46 b66 b49 (neg2 b92)
  have b75 : v 75 := u5x1 (d3320 v h) b46 (neg2 b92) b49 b66
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b65 : v 65 := u3x1 (d1861 v h) b12 b6
  have b18 : ¬ v 18 := u8x0 (d3546 v h) (neg2 b32) (neg2 b44) b66 b49 (neg2 b64) (neg2 b33) (neg2 b60)
  exact u3x3 h.g8.c1440 (neg2 b92) (neg2 b65) b18

theorem d3550 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 5 ∨ v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : ¬ v 49 := u6x0 (d3544 v h) (neg2 b5) b59 (neg2 b33) b63 (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u6x0 (d3539 v h) (neg2 b5) b59 (neg2 b33) b63 (neg2 b60)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b68 : v 68 := u3x1 (d1849 v h) (neg2 b60) b7
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b66 : v 66 := u7x0 (d3549 v h) b6 (neg2 b5) b59 (neg2 b33) b63 (neg2 b60)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b27 : v 27 := u4x2 h.g4.c893 b24 b63 (neg2 b68)
  have b44 : ¬ v 44 := u4x2 h.g2.c430 (neg2 b23) (neg2 b27) (neg2 b48)
  have b12 : ¬ v 12 := u3x2 (d1811 v h) (neg2 b27) (neg2 b22)
  have b47 : v 47 := u4x1 h.g6.c1176 b44 b59 b49
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b54 : ¬ v 54 := u7x1 (d3404 v h) (neg2 b33) (neg2 b47) (neg2 b88) (neg2 b66) b63 (neg2 b48)
  have b31 : v 31 := u5x0 (d3350 v h) b34 (neg2 b88) b69 b63
  have b45 : v 45 := u11x4 (d3540 v h) b6 b12 b54 (neg2 b66) b44 b89 (neg2 b5) b59 b87 (neg2 b92)
  exact u4x4 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b45) (neg2 b47)

theorem d3551 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 65 ∨ ¬ v 32 ∨ v 66 ∨ v 14 ∨ v 49 ∨ ¬ v 88 ∨ ¬ v 5 ∨ v 59 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b31 : ¬ v 31 := u7x3 (d2696 v h) b8 b14 (neg2 b92) (neg2 b88) b59 (neg2 b5)
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b34 : v 34 := u4x2 h.g5.c973 b31 b63 b65
  have b46 : v 46 := u5x0 (d1587 v h) b66 b49 (neg2 b12) (neg2 b92)
  exact u4x4 h.g2.c500 (neg2 b32) (neg2 b34) (neg2 b46) (neg2 b48)

theorem d3552 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ v 66 ∨ ¬ v 5 ∨ v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b6 : v 6 := u6x0 (d3550 v h) (neg2 b5) b59 (neg2 b33) b63 (neg2 b60)
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b49 : ¬ v 49 := u6x0 (d3544 v h) (neg2 b5) b59 (neg2 b33) b63 (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u6x0 (d3539 v h) (neg2 b5) b59 (neg2 b33) b63 (neg2 b60)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b32 : v 32 := u6x0 (d3545 v h) (neg2 b44) b66 (neg2 b88) (neg2 b5) (neg2 b60)
  have b18 : ¬ v 18 := u8x0 (d3546 v h) (neg2 b32) (neg2 b44) b66 b49 (neg2 b64) (neg2 b33) (neg2 b60)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b8 : v 8 := u11x0 (d3551 v h) b65 (neg2 b32) b66 b14 b49 (neg2 b88) (neg2 b5) b59 b63 (neg2 b60)
  have b41 : v 41 := u8x0 (d2274 v h) b65 (neg2 b8) (neg2 b13) (neg2 b5) (neg2 b6) b66 b63
  have b31 : ¬ v 31 := u4x2 h.g0.c201 (neg2 b6) (neg2 b8) (neg2 b32)
  have b37 : ¬ v 37 := u4x0 h.g3.c535 (neg2 b41) (neg2 b44) (neg2 b48)
  have b34 : v 34 := u4x2 h.g5.c973 b31 b63 b65
  have b72 : ¬ v 72 := u2x0 (d1882 v h) b37
  exact u11x11 (d2275 v h) b65 b72 (neg2 b8) (neg2 b92) (neg2 b13) (neg2 b5) (neg2 b6) (neg2 b34) (neg2 b32) b66 b63

theorem d3553 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 5 ∨ v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : ¬ v 49 := u6x0 (d3544 v h) (neg2 b5) b59 (neg2 b33) b63 (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u6x0 (d3539 v h) (neg2 b5) b59 (neg2 b33) b63 (neg2 b60)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b44 : ¬ v 44 := u7x0 (d3552 v h) b66 (neg2 b5) b59 (neg2 b33) b63 (neg2 b60)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b47 : v 47 := u4x1 h.g6.c1176 b44 b59 b49
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b32 : ¬ v 32 := u4x0 h.g2.c499 (neg2 b33) (neg2 b46) (neg2 b47)
  exact u6x6 (d3548 v h) b32 b34 b66 (neg2 b88) (neg2 b5) (neg2 b60)

theorem d3554 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b68 : v 68 := u3x1 (d1849 v h) (neg2 b60) b7
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b89 : ¬ v 89 := u6x0 (d3539 v h) (neg2 b5) b59 (neg2 b33) b63 (neg2 b60)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b49 : ¬ v 49 := u6x0 (d3544 v h) (neg2 b5) b59 (neg2 b33) b63 (neg2 b60)
  have b6 : v 6 := u6x0 (d3550 v h) (neg2 b5) b59 (neg2 b33) b63 (neg2 b60)
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b66 : v 66 := u6x0 (d3553 v h) (neg2 b5) b59 (neg2 b33) b63 (neg2 b60)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x1 (d1808 v h) (neg2 b22) (neg2 b6)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b67 : ¬ v 67 := u4x2 h.g4.c890 b24 b63 (neg2 b68)
  have b27 : v 27 := u4x2 h.g4.c893 b24 b63 (neg2 b68)
  have b8 : v 8 := u3x2 (d1866 v h) b67 b14
  have b44 : ¬ v 44 := u4x2 h.g2.c430 (neg2 b23) (neg2 b27) (neg2 b48)
  have b47 : v 47 := u4x1 h.g6.c1176 b44 b59 b49
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b31 : v 31 := u5x0 (d3350 v h) b34 (neg2 b88) b69 b63
  have b45 : ¬ v 45 := u4x2 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b47)
  have b39 : v 39 := u8x0 (d3543 v h) b72 (neg2 b31) (neg2 b88) (neg2 b5) (neg2 b33) b63 (neg2 b60)
  have b76 : ¬ v 76 := u4x2 h.g6.c1188 b45 b63 b49
  have b38 : ¬ v 38 := u4x2 h.g0.c222 (neg2 b6) (neg2 b8) (neg2 b39)
  have b36 : ¬ v 36 := u3x0 (d1821 v h) (neg2 b39) (neg2 b8)
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b73 : ¬ v 73 := u3x1 h.g7.c1409 (neg2 b88) b38
  have b46 : v 46 := u3x2 h.g8.c1443 (neg2 b92) (neg2 b77)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b41 : ¬ v 41 := u4x1 h.g3.c542 (neg2 b39) (neg2 b46) (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g3.c541 (neg2 b39) (neg2 b46) (neg2 b47)
  exact u4x4 h.g5.c1046 b36 b40 b41 (neg2 b74)

theorem d3555 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 66 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b5 : ¬ v 5 := u5x0 (d3554 v h) b59 (neg2 b33) b63 (neg2 b60)
  have b89 : v 89 := u3x1 (d3526 v h) b5 (neg2 b60)
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b61 : v 61 := u4x3 h.g6.c1174 b44 b47 b59
  have b77 : ¬ v 77 := u4x3 h.g6.c1175 b44 b47 b59
  have b8 : v 8 := u3x2 h.g8.c1439 (neg2 b92) (neg2 b61)
  have b6 : v 6 := u3x2 h.g7.c1414 (neg2 b89) (neg2 b61)
  have b43 : v 43 := u4x0 (d1645 v h) b47 b77 b62
  have b74 : ¬ v 74 := u5x0 (d1946 v h) (neg2 b92) (neg2 b89) (neg2 b8) (neg2 b6)
  have b35 : v 35 := u13x0 (d3130 v h) (neg2 b49) (neg2 b43) b7 (neg2 b6) (neg2 b89) (neg2 b65) b66 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8)
  have b72 : v 72 := u12x0 (d3125 v h) (neg2 b35) (neg2 b43) (neg2 b49) b74 (neg2 b6) b66 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8)
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b38 : ¬ v 38 := u3x0 (d1820 v h) (neg2 b36) (neg2 b6)
  have b42 : ¬ v 42 := u4x1 h.g3.c531 (neg2 b36) (neg2 b43) (neg2 b49)
  have b41 : ¬ v 41 := u4x1 h.g3.c530 (neg2 b36) (neg2 b43) (neg2 b48)
  exact u4x4 h.g5.c1092 b38 (neg2 b72) b41 b42

theorem d3556 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 61 ∨ ¬ v 16 ∨ ¬ v 32 ∨ ¬ v 18 ∨ v 59 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b40 : ¬ v 40 := u4x3 h.g2.c478 (neg2 b32) (neg2 b33) (neg2 b39)
  have b37 : ¬ v 37 := u4x2 h.g1.c323 (neg2 b16) (neg2 b18) (neg2 b39)
  exact u4x4 h.g5.c1066 b37 b40 b59 b61

theorem d3557 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 23 ∨ ¬ v 16 ∨ v 19 ∨ ¬ v 24 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b37 : v 37 := u2x1 (d1882 v h) (neg2 b72)
  have b15 : ¬ v 15 := u3x1 (d1605 v h) (neg2 b72) (neg2 b16)
  have b42 : ¬ v 42 := u3x1 (d1788 v h) (neg2 b37) (neg2 b13)
  have b38 : ¬ v 38 := u4x3 h.g2.c406 (neg2 b23) (neg2 b24) (neg2 b37)
  have b64 : ¬ v 64 := u4x2 h.g4.c772 b15 b19 b62
  exact u4x4 h.g5.c1086 b38 (neg2 b72) b64 b42

theorem d3558 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 66 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b68 : v 68 := u3x1 (d1849 v h) (neg2 b60) b7
  have b5 : ¬ v 5 := u5x0 (d3554 v h) b59 (neg2 b33) b63 (neg2 b60)
  have b89 : v 89 := u3x1 (d3526 v h) b5 (neg2 b60)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b47 : v 47 := u7x0 (d3555 v h) b66 (neg2 b49) b59 (neg2 b33) b63 (neg2 b60)
  have b32 : v 32 := u6x2 (d3424 v h) (neg2 b47) (neg2 b49) (neg2 b33) b66 (neg2 b48)
  have b19 : ¬ v 19 := u4x1 h.g1.c310 (neg2 b18) (neg2 b32) (neg2 b33)
  have b16 : v 16 := u4x0 h.g4.c797 b19 b59 (neg2 b65)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b31 : v 31 := u4x0 h.g5.c975 b63 b34 b35
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b23 : v 23 := u4x0 h.g4.c878 b26 b59 (neg2 b68)
  have b72 : ¬ v 72 := u6x0 (d3557 v h) (neg2 b23) (neg2 b16) b19 (neg2 b24) (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b39 : ¬ v 39 := u7x0 (d3556 v h) b61 (neg2 b16) (neg2 b32) (neg2 b18) b59 (neg2 b33)
  exact u10x10 (d2972 v h) b39 b72 b61 (neg2 b92) (neg2 b31) (neg2 b33) (neg2 b49) (neg2 b47) (neg2 b13) b63

theorem d3559 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u5x0 (d3554 v h) b59 (neg2 b33) b63 (neg2 b60)
  have b89 : v 89 := u3x1 (d3526 v h) b5 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b47 : v 47 := u7x0 (d3555 v h) b66 (neg2 b49) b59 (neg2 b33) b63 (neg2 b60)
  have b61 : v 61 := u7x0 (d3558 v h) b66 (neg2 b49) b59 (neg2 b33) b63 (neg2 b60)
  have b8 : v 8 := u3x2 h.g8.c1439 (neg2 b92) (neg2 b61)
  have b6 : v 6 := u3x2 h.g7.c1414 (neg2 b89) (neg2 b61)
  exact u10x10 (d3132 v h) (neg2 b49) (neg2 b47) (neg2 b6) (neg2 b89) b66 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8)

theorem d3560 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b68 : v 68 := u3x1 (d1849 v h) (neg2 b60) b7
  have b5 : ¬ v 5 := u5x0 (d3554 v h) b59 (neg2 b33) b63 (neg2 b60)
  have b89 : v 89 := u3x1 (d3526 v h) b5 (neg2 b60)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b66 : v 66 := u6x0 (d3559 v h) (neg2 b49) b59 (neg2 b33) b63 (neg2 b60)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b61 : ¬ v 61 := u4x2 (d3135 v h) (neg2 b89) (neg2 b22) (neg2 b68)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b47 : v 47 := u4x1 h.g6.c1174 b44 b59 b61
  have b54 : v 54 := u6x0 (d3187 v h) (neg2 b24) b59 b61 (neg2 b89) (neg2 b66)
  exact u8x8 (d3185 v h) (neg2 b49) (neg2 b54) (neg2 b47) (neg2 b89) b69 b78 (neg2 b33) b63

theorem d3561 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 72 ∨ ¬ v 35 ∨ v 61 ∨ ¬ v 44 ∨ v 66 ∨ ¬ v 33 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b42 : v 42 := u6x1 (d3234 v h) b39 (neg2 b44) (neg2 b92) b66 (neg2 b48)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b40 : ¬ v 40 := u4x2 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b42)
  have b37 : ¬ v 37 := u3x0 (d1788 v h) (neg2 b42) (neg2 b13)
  exact u4x4 h.g5.c1069 b37 b40 (neg2 b73) b61

theorem d3562 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 39 ∨ v 72 ∨ ¬ v 64 ∨ v 61 ∨ ¬ v 44 ∨ ¬ v 65 ∨ v 59 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b40 : ¬ v 40 := u5x3 (d2557 v h) (neg2 b65) (neg2 b39) (neg2 b64) (neg2 b75)
  have b73 : ¬ v 73 := u5x1 (d2508 v h) b40 b61 b62 (neg2 b75)
  have b37 : v 37 := u4x0 h.g5.c1066 b40 b59 b61
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b36 : ¬ v 36 := u3x2 (d1574 v h) (neg2 b75) (neg2 b37)
  have b41 : ¬ v 41 := u4x1 h.g3.c535 (neg2 b37) (neg2 b44) (neg2 b48)
  exact u4x4 h.g5.c1046 b36 b40 b41 (neg2 b74)

theorem d3563 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 64 ∨ ¬ v 35 ∨ v 8 ∨ v 61 ∨ ¬ v 44 ∨ v 66 ∨ v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b49 : ¬ v 49 := u5x0 (d3560 v h) b59 (neg2 b33) b63 (neg2 b60)
  have b5 : ¬ v 5 := u5x0 (d3554 v h) b59 (neg2 b33) b63 (neg2 b60)
  have b89 : v 89 := u3x1 (d3526 v h) b5 (neg2 b60)
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b68 : v 68 := u3x1 (d1849 v h) (neg2 b60) b7
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b39 : v 39 := u8x0 (d3561 v h) b72 (neg2 b35) b61 (neg2 b44) b66 (neg2 b33) (neg2 b60)
  have b75 : ¬ v 75 := u9x0 (d3562 v h) (neg2 b39) b72 (neg2 b64) b61 (neg2 b44) (neg2 b65) b59 (neg2 b60)
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  exact u15x15 (d3034 v h) (neg2 b35) b72 (neg2 b45) (neg2 b46) b66 (neg2 b44) (neg2 b33) (neg2 b89) (neg2 b65) b63 (neg2 b92) (neg2 b68) (neg2 b13) b62 b8

theorem d3564 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 44 ∨ v 66 ∨ v 49 ∨ ¬ v 89 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b37 : v 37 := u2x1 (d1882 v h) (neg2 b72)
  have b75 : ¬ v 75 := u2x1 (d2504 v h) (neg2 b72)
  have b41 : ¬ v 41 := u4x1 h.g3.c535 (neg2 b37) (neg2 b44) (neg2 b48)
  have b42 : ¬ v 42 := u3x1 (d1788 v h) (neg2 b37) (neg2 b13)
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b38 : v 38 := u4x0 h.g5.c1092 (neg2 b72) b41 b42
  have b39 : v 39 := u6x0 (d3234 v h) b42 (neg2 b44) (neg2 b92) b66 (neg2 b48)
  exact u4x4 h.g3.c537 (neg2 b38) (neg2 b39) (neg2 b45) (neg2 b46)

theorem d3565 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 35 ∨ v 61 ∨ v 47 ∨ v 66 ∨ v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b5 : ¬ v 5 := u5x0 (d3554 v h) b59 (neg2 b33) b63 (neg2 b60)
  have b89 : v 89 := u3x1 (d3526 v h) b5 (neg2 b60)
  have b49 : ¬ v 49 := u5x0 (d3560 v h) b59 (neg2 b33) b63 (neg2 b60)
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b72 : ¬ v 72 := u7x0 (d3564 v h) (neg2 b44) b66 b49 (neg2 b89) b63 (neg2 b60)
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b68 : v 68 := u3x1 (d1849 v h) (neg2 b60) b7
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b64 : ¬ v 64 := u11x1 (d3563 v h) b72 (neg2 b35) b8 b61 (neg2 b44) b66 b59 (neg2 b33) b63 (neg2 b60)
  have b75 : ¬ v 75 := u3x2 (d2560 v h) b64 (neg2 b48)
  have b45 : v 45 := u4x0 h.g6.c1203 b47 b64 b49
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  exact u15x15 (d3034 v h) (neg2 b35) b72 (neg2 b45) (neg2 b46) b66 (neg2 b44) (neg2 b33) (neg2 b89) (neg2 b65) b63 (neg2 b92) (neg2 b68) (neg2 b13) b62 b8

theorem d3566 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 14 ∨ ¬ v 35 ∨ v 72 ∨ v 66 ∨ v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b49 : ¬ v 49 := u5x0 (d3560 v h) b59 (neg2 b33) b63 (neg2 b60)
  have b5 : ¬ v 5 := u5x0 (d3554 v h) b59 (neg2 b33) b63 (neg2 b60)
  have b89 : v 89 := u3x1 (d3526 v h) b5 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  exact u11x11 (d3033 v h) (neg2 b14) (neg2 b35) b72 (neg2 b45) (neg2 b46) b66 (neg2 b33) (neg2 b89) b63 (neg2 b92) b62

theorem d3567 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 6 ∨ v 47 ∨ v 66 ∨ v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : ¬ v 5 := u5x0 (d3554 v h) b59 (neg2 b33) b63 (neg2 b60)
  have b89 : v 89 := u3x1 (d3526 v h) b5 (neg2 b60)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b49 : ¬ v 49 := u5x0 (d3560 v h) b59 (neg2 b33) b63 (neg2 b60)
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b72 : ¬ v 72 := u7x0 (d3564 v h) (neg2 b44) b66 b49 (neg2 b89) b63 (neg2 b60)
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b39 : v 39 := u8x0 (d3561 v h) b72 (neg2 b35) b61 (neg2 b44) b66 (neg2 b33) (neg2 b60)
  have b8 : v 8 := u9x0 (d3565 v h) (neg2 b35) b61 b47 b66 b59 (neg2 b33) b63 (neg2 b60)
  have b12 : ¬ v 12 := u6x0 (d2452 v h) b49 (neg2 b48) (neg2 b92) b66 (neg2 b8)
  have b14 : v 14 := u4x3 h.g4.c705 b6 b63 b12
  have b75 : v 75 := u9x0 (d3566 v h) (neg2 b14) (neg2 b35) b72 b66 b59 (neg2 b33) b63 (neg2 b60)
  have b64 : v 64 := u3x0 (d2560 v h) (neg2 b48) (neg2 b75)
  exact u9x9 (d3562 v h) (neg2 b75) (neg2 b39) b72 (neg2 b64) b61 (neg2 b44) (neg2 b65) b59 (neg2 b60)

theorem d3568 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 47 ∨ v 66 ∨ v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : ¬ v 49 := u5x0 (d3560 v h) b59 (neg2 b33) b63 (neg2 b60)
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b68 : v 68 := u3x1 (d1849 v h) (neg2 b60) b7
  have b5 : ¬ v 5 := u5x0 (d3554 v h) b59 (neg2 b33) b63 (neg2 b60)
  have b89 : v 89 := u3x1 (d3526 v h) b5 (neg2 b60)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b35 : ¬ v 35 := u8x0 (d3567 v h) b6 b47 b66 b59 (neg2 b33) b63 (neg2 b60)
  have b31 : v 31 := u7x1 (d3031 v h) b35 (neg2 b44) b47 (neg2 b89) b5 b63
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b45 : ¬ v 45 := u6x3 (d2123 v h) (neg2 b33) (neg2 b24) b59 b61 (neg2 b31)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b64 : v 64 := u4x2 h.g6.c1185 b45 b63 b49
  have b32 : v 32 := u5x0 (d3041 v h) b35 b69 b66 (neg2 b92)
  exact u8x8 (d3546 v h) (neg2 b18) (neg2 b32) (neg2 b44) b66 b49 (neg2 b64) (neg2 b33) (neg2 b60)

theorem d3569 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 35 ∨ v 47 ∨ v 66 ∨ v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : v 6 := u7x0 (d3568 v h) b47 b66 b59 (neg2 b33) b63 (neg2 b60)
  have b5 : ¬ v 5 := u5x0 (d3554 v h) b59 (neg2 b33) b63 (neg2 b60)
  have b89 : v 89 := u3x1 (d3526 v h) b5 (neg2 b60)
  have b49 : ¬ v 49 := u5x0 (d3560 v h) b59 (neg2 b33) b63 (neg2 b60)
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b72 : ¬ v 72 := u7x0 (d3564 v h) (neg2 b44) b66 b49 (neg2 b89) b63 (neg2 b60)
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b39 : v 39 := u8x0 (d3561 v h) b72 (neg2 b35) b61 (neg2 b44) b66 (neg2 b33) (neg2 b60)
  have b8 : v 8 := u9x0 (d3565 v h) (neg2 b35) b61 b47 b66 b59 (neg2 b33) b63 (neg2 b60)
  have b45 : ¬ v 45 := u6x2 (d2450 v h) (neg2 b6) b49 (neg2 b92) b66 (neg2 b8)
  have b64 : v 64 := u4x2 h.g6.c1185 b45 b63 b49
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  exact u9x9 (d3562 v h) (neg2 b75) (neg2 b39) b72 (neg2 b64) b61 (neg2 b44) (neg2 b65) b59 (neg2 b60)

theorem d3570 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 47 ∨ v 66 ∨ v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : v 6 := u7x0 (d3568 v h) b47 b66 b59 (neg2 b33) b63 (neg2 b60)
  have b5 : ¬ v 5 := u5x0 (d3554 v h) b59 (neg2 b33) b63 (neg2 b60)
  have b89 : v 89 := u3x1 (d3526 v h) b5 (neg2 b60)
  have b49 : ¬ v 49 := u5x0 (d3560 v h) b59 (neg2 b33) b63 (neg2 b60)
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b72 : ¬ v 72 := u7x0 (d3564 v h) (neg2 b44) b66 b49 (neg2 b89) b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b61 : v 61 := u8x0 (d3569 v h) (neg2 b35) b47 b66 b59 (neg2 b33) b63 (neg2 b60)
  have b8 : v 8 := u3x2 h.g8.c1439 (neg2 b92) (neg2 b61)
  have b77 : ¬ v 77 := u5x0 (d2722 v h) (neg2 b89) (neg2 b92) (neg2 b8) (neg2 b6)
  have b45 : ¬ v 45 := u6x2 (d2450 v h) (neg2 b6) b49 (neg2 b92) b66 (neg2 b8)
  have b74 : ¬ v 74 := u5x0 (d1946 v h) (neg2 b92) (neg2 b89) (neg2 b8) (neg2 b6)
  have b43 : v 43 := u4x0 (d1645 v h) b47 b77 b62
  have b64 : v 64 := u4x2 h.g6.c1185 b45 b63 b49
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b42 : v 42 := u8x0 (d3122 v h) (neg2 b73) b72 (neg2 b6) b66 (neg2 b92) b63 (neg2 b8)
  have b54 : ¬ v 54 := u8x0 (d2852 v h) (neg2 b19) b78 (neg2 b35) b66 (neg2 b18) (neg2 b92) (neg2 b33)
  have b40 : ¬ v 40 := u4x2 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b42)
  have b50 : v 50 := u8x0 (d3115 v h) b54 (neg2 b6) (neg2 b89) b7 b62 (neg2 b92) (neg2 b8)
  have b36 : v 36 := u4x0 h.g5.c1042 b40 (neg2 b73) b62
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b56 : ¬ v 56 := u4x3 h.g3.c552 (neg2 b36) (neg2 b42) (neg2 b50)
  exact u5x5 (d2415 v h) b53 b56 b78 b66 (neg2 b92)

theorem d3571 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 66 ∨ v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : ¬ v 49 := u5x0 (d3560 v h) b59 (neg2 b33) b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b68 : v 68 := u3x1 (d1849 v h) (neg2 b60) b7
  have b5 : ¬ v 5 := u5x0 (d3554 v h) b59 (neg2 b33) b63 (neg2 b60)
  have b89 : v 89 := u3x1 (d3526 v h) b5 (neg2 b60)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b6 : v 6 := u7x0 (d3568 v h) b47 b66 b59 (neg2 b33) b63 (neg2 b60)
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  have b35 : ¬ v 35 := u7x0 (d3570 v h) b47 b66 b59 (neg2 b33) b63 (neg2 b60)
  have b31 : v 31 := u7x1 (d3031 v h) b35 (neg2 b44) b47 (neg2 b89) b5 b63
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b23 : v 23 := u4x0 h.g4.c878 b26 b59 (neg2 b68)
  have b27 : v 27 := u4x2 h.g4.c857 b22 b26 (neg2 b68)
  exact u4x4 h.g2.c430 (neg2 b23) (neg2 b27) (neg2 b44) (neg2 b48)

theorem d3572 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ ¬ v 35 ∨ v 72 ∨ v 6 ∨ v 66 ∨ v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b75 : ¬ v 75 := u3x2 (d2560 v h) b64 (neg2 b48)
  have b14 : v 14 := u3x0 (d1857 v h) b64 b6
  exact u9x9 (d3566 v h) b75 (neg2 b14) (neg2 b35) b72 b66 b59 (neg2 b33) b63 (neg2 b60)

theorem d3573 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 44 ∨ v 6 ∨ v 66 ∨ v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : ¬ v 5 := u5x0 (d3554 v h) b59 (neg2 b33) b63 (neg2 b60)
  have b89 : v 89 := u3x1 (d3526 v h) b5 (neg2 b60)
  have b49 : ¬ v 49 := u5x0 (d3560 v h) b59 (neg2 b33) b63 (neg2 b60)
  have b72 : ¬ v 72 := u7x0 (d3564 v h) (neg2 b44) b66 b49 (neg2 b89) b63 (neg2 b60)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b39 : v 39 := u8x0 (d3561 v h) b72 (neg2 b35) b61 (neg2 b44) b66 (neg2 b33) (neg2 b60)
  have b64 : v 64 := u9x0 (d3572 v h) (neg2 b35) b72 b6 b66 b59 (neg2 b33) b63 (neg2 b60)
  have b8 : v 8 := u11x3 (d3563 v h) b72 (neg2 b64) (neg2 b35) b61 (neg2 b44) b66 b59 (neg2 b33) b63 (neg2 b60)
  have b75 : ¬ v 75 := u9x0 (d3562 v h) (neg2 b39) b72 (neg2 b64) b61 (neg2 b44) (neg2 b65) b59 (neg2 b60)
  have b12 : ¬ v 12 := u6x0 (d2452 v h) b49 (neg2 b48) (neg2 b92) b66 (neg2 b8)
  have b14 : ¬ v 14 := u9x1 (d3566 v h) b75 (neg2 b35) b72 b66 b59 (neg2 b33) b63 (neg2 b60)
  exact u4x4 h.g4.c705 b6 b63 b12 b14

theorem d3574 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ v 6 ∨ v 66 ∨ v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b47 : v 47 := u6x0 (d3571 v h) b66 b59 (neg2 b33) b63 (neg2 b60)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b49 : ¬ v 49 := u5x0 (d3560 v h) b59 (neg2 b33) b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b5 : ¬ v 5 := u5x0 (d3554 v h) b59 (neg2 b33) b63 (neg2 b60)
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b35 : ¬ v 35 := u8x0 (d3573 v h) (neg2 b44) b6 b66 b59 (neg2 b33) b63 (neg2 b60)
  have b31 : v 31 := u4x0 h.g5.c975 b63 b34 b35
  have b32 : v 32 := u4x0 h.g5.c1002 b66 b34 b35
  have b45 : ¬ v 45 := u4x2 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b47)
  have b64 : ¬ v 64 := u8x5 (d3546 v h) (neg2 b18) (neg2 b32) (neg2 b44) b66 b49 (neg2 b33) (neg2 b60)
  exact u4x4 h.g6.c1185 b45 b63 b64 b49

theorem d3575 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 47 ∨ v 66 ∨ v 49 ∨ ¬ v 89 ∨ ¬ v 65 ∨ v 59 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b68 : v 68 := u3x1 (d1849 v h) (neg2 b60) b7
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b27 : ¬ v 27 := u4x1 h.g2.c434 (neg2 b24) (neg2 b45) (neg2 b48)
  have b26 : ¬ v 26 := u4x1 h.g2.c433 (neg2 b24) (neg2 b45) (neg2 b47)
  have b20 : ¬ v 20 := u4x1 h.g1.c353 (neg2 b18) (neg2 b46) (neg2 b48)
  have b19 : ¬ v 19 := u4x1 h.g1.c352 (neg2 b18) (neg2 b46) (neg2 b47)
  have b23 : v 23 := u4x0 h.g4.c878 b26 b59 (neg2 b68)
  have b22 : v 22 := u4x0 h.g4.c857 b26 b27 (neg2 b68)
  have b16 : v 16 := u4x0 h.g4.c803 b19 b20 (neg2 b65)
  have b15 : v 15 := u4x0 h.g4.c775 b19 b20 b62
  exact u4x4 h.g1.c274 (neg2 b15) (neg2 b16) (neg2 b22) (neg2 b23)

theorem d3576 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 35 ∨ ¬ v 75 ∨ v 66 ∨ ¬ v 65 ∨ v 59 ∨ ¬ v 33 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b64 : v 64 := u3x0 (d2560 v h) (neg2 b48) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b39 : ¬ v 39 := u9x1 (d3562 v h) (neg2 b75) b72 (neg2 b64) b61 (neg2 b44) (neg2 b65) b59 (neg2 b60)
  exact u8x8 (d3561 v h) b39 b72 (neg2 b35) b61 (neg2 b44) b66 (neg2 b33) (neg2 b60)

theorem d3577 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : ¬ v 49 := u5x0 (d3560 v h) b59 (neg2 b33) b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b5 : ¬ v 5 := u5x0 (d3554 v h) b59 (neg2 b33) b63 (neg2 b60)
  have b65 : v 65 := u3x2 (d1840 v h) b5 (neg2 b60)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b89 : v 89 := u3x1 (d3526 v h) b5 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b47 : v 47 := u6x0 (d3571 v h) b66 b59 (neg2 b33) b63 (neg2 b60)
  have b75 : v 75 := u9x0 (d3575 v h) (neg2 b47) b66 b49 (neg2 b89) (neg2 b65) b59 b63 (neg2 b60)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b64 : v 64 := u3x0 (d2560 v h) (neg2 b48) (neg2 b75)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b6 : v 6 := u7x1 (d3574 v h) (neg2 b44) b66 b59 (neg2 b33) b63 (neg2 b60)
  have b32 : ¬ v 32 := u8x1 (d3546 v h) (neg2 b18) (neg2 b44) b66 b49 (neg2 b64) (neg2 b33) (neg2 b60)
  have b35 : v 35 := u5x1 (d3041 v h) b32 b69 b66 (neg2 b92)
  have b54 : ¬ v 54 := u8x0 (d2852 v h) (neg2 b19) b78 (neg2 b35) b66 (neg2 b18) (neg2 b92) (neg2 b33)
  have b61 : v 61 := u8x0 (d3576 v h) (neg2 b35) (neg2 b75) b66 (neg2 b65) b59 (neg2 b33) (neg2 b60)
  have b8 : v 8 := u3x2 h.g8.c1439 (neg2 b92) (neg2 b61)
  have b74 : ¬ v 74 := u5x0 (d1946 v h) (neg2 b92) (neg2 b89) (neg2 b8) (neg2 b6)
  have b50 : v 50 := u8x0 (d3115 v h) b54 (neg2 b6) (neg2 b89) b7 b62 (neg2 b92) (neg2 b8)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b42 : v 42 := u8x0 (d3122 v h) (neg2 b73) b72 (neg2 b6) b66 (neg2 b92) b63 (neg2 b8)
  have b56 : v 56 := u5x1 (d2415 v h) b53 b78 b66 (neg2 b92)
  have b40 : ¬ v 40 := u4x2 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b42)
  have b36 : ¬ v 36 := u4x0 h.g3.c552 (neg2 b42) (neg2 b50) (neg2 b56)
  exact u4x4 h.g5.c1042 b36 b40 (neg2 b73) b62

theorem d3578 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b68 : v 68 := u3x1 (d1849 v h) (neg2 b60) b7
  have b5 : ¬ v 5 := u5x0 (d3554 v h) b59 (neg2 b33) b63 (neg2 b60)
  have b89 : v 89 := u3x1 (d3526 v h) b5 (neg2 b60)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b49 : ¬ v 49 := u5x0 (d3560 v h) b59 (neg2 b33) b63 (neg2 b60)
  have b66 : v 66 := u5x0 (d3577 v h) b59 (neg2 b33) b63 (neg2 b60)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b61 : v 61 := u8x1 (d3484 v h) (neg2 b24) b59 (neg2 b33) b49 (neg2 b66) (neg2 b89) b63
  exact u4x4 (d3135 v h) (neg2 b89) (neg2 b22) (neg2 b61) (neg2 b68)

theorem d3579 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 69 ∨ ¬ v 45 ∨ ¬ v 14 ∨ ¬ v 89 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b52 : v 52 := u7x0 (d2996 v h) b54 b78 (neg2 b14) (neg2 b89) b63 b62
  have b55 : v 55 := u4x2 h.g6.c1261 b50 b54 b62
  exact u4x4 h.g3.c581 (neg2 b45) (neg2 b48) (neg2 b52) (neg2 b55)

theorem d3580 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 35 ∨ ¬ v 45 ∨ ¬ v 46 ∨ ¬ v 14 ∨ ¬ v 89 ∨ v 66 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b69 : v 69 := u5x3 (d1998 v h) b31 (neg2 b89) b35 b63
  have b19 : v 19 := u6x1 (d3037 v h) b35 b31 (neg2 b89) (neg2 b65) b63
  have b64 : v 64 := u4x2 h.g5.c969 b31 b63 b35
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b54 : v 54 := u7x0 (d3579 v h) (neg2 b69) (neg2 b45) (neg2 b14) (neg2 b89) b63 (neg2 b60)
  have b39 : v 39 := u12x0 (d3451 v h) (neg2 b54) (neg2 b19) (neg2 b34) (neg2 b64) b72 (neg2 b14) (neg2 b33) (neg2 b92) b66 (neg2 b65) b62
  have b38 : ¬ v 38 := u4x0 h.g3.c537 (neg2 b39) (neg2 b45) (neg2 b46)
  have b41 : ¬ v 41 := u4x1 h.g3.c542 (neg2 b39) (neg2 b46) (neg2 b48)
  have b40 : ¬ v 40 := u4x3 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39)
  have b42 : ¬ v 42 := u4x1 h.g3.c543 (neg2 b39) (neg2 b46) (neg2 b49)
  exact u4x4 h.g6.c1101 b38 b40 b41 b42

theorem d3581 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 45 ∨ ¬ v 46 ∨ ¬ v 14 ∨ ¬ v 89 ∨ v 66 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b31 : v 31 := u11x0 (d3580 v h) b35 (neg2 b45) (neg2 b46) (neg2 b14) (neg2 b89) b66 (neg2 b49) (neg2 b33) b63 (neg2 b60)
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b32 : ¬ v 32 := u4x1 h.g2.c495 (neg2 b31) (neg2 b45) (neg2 b46)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  exact u5x5 (d3041 v h) b32 b35 b69 b66 (neg2 b92)

theorem d3582 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 45 ∨ ¬ v 46 ∨ v 66 ∨ ¬ v 49 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b55 : ¬ v 55 := u4x3 h.g3.c581 (neg2 b45) (neg2 b48) (neg2 b52)
  have b56 : ¬ v 56 := u4x3 h.g3.c582 (neg2 b45) (neg2 b49) (neg2 b52)
  have b53 : ¬ v 53 := u4x3 h.g3.c579 (neg2 b45) (neg2 b46) (neg2 b52)
  exact u4x4 h.g7.c1326 b53 b66 b55 b56

theorem d3583 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 89 ∨ v 47 ∨ v 66 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b59 : v 59 := u4x0 (d3578 v h) (neg2 b33) b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b43 : ¬ v 43 := u4x0 (d3267 v h) (neg2 b49) b6 (neg2 b48)
  have b14 : v 14 := u4x3 h.g3.c702 b6 b63 (neg2 b59)
  have b77 : v 77 := u4x2 (d1645 v h) b43 b47 b62
  have b46 : v 46 := u3x2 h.g8.c1443 (neg2 b92) (neg2 b77)
  have b45 : v 45 := u3x2 h.g7.c1418 (neg2 b89) (neg2 b77)
  have b35 : v 35 := u10x0 (d3581 v h) (neg2 b45) (neg2 b46) (neg2 b14) (neg2 b89) b66 (neg2 b49) (neg2 b33) b63 (neg2 b60)
  have b72 : v 72 := u11x2 (d3033 v h) (neg2 b14) (neg2 b35) (neg2 b45) (neg2 b46) b66 (neg2 b33) (neg2 b89) b63 (neg2 b92) b62
  have b78 : ¬ v 78 := u2x0 (d1616 v h) (neg2 b72)
  have b52 : ¬ v 52 := u6x0 (d3582 v h) (neg2 b45) (neg2 b46) b66 (neg2 b49) (neg2 b48)
  have b56 : v 56 := u5x1 (d2004 v h) b52 (neg2 b89) b63 b78
  have b54 : v 54 := u7x1 (d2996 v h) b52 b78 (neg2 b14) (neg2 b89) b63 b62
  exact u4x4 h.g3.c524 (neg2 b33) (neg2 b35) (neg2 b54) (neg2 b56)

theorem d3584 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 6 ∨ ¬ v 89 ∨ ¬ v 49 ∨ ¬ v 59 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b45 : v 45 := u3x2 h.g7.c1418 (neg2 b89) (neg2 b77)
  have b8 : ¬ v 8 := u5x3 (d2722 v h) (neg2 b77) (neg2 b89) (neg2 b92) (neg2 b6)
  have b14 : ¬ v 14 := u4x1 h.g1.c246 (neg2 b6) (neg2 b45) (neg2 b49)
  exact u3x3 (d1869 v h) (neg2 b59) b14 b8

theorem d3585 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 47 ∨ v 66 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b59 : v 59 := u4x0 (d3578 v h) (neg2 b33) b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b6 : v 6 := u8x0 (d3583 v h) (neg2 b89) b47 b66 (neg2 b49) (neg2 b33) b63 (neg2 b60)
  have b77 : ¬ v 77 := u6x0 (d3584 v h) (neg2 b6) (neg2 b89) (neg2 b49) (neg2 b59) (neg2 b92)
  have b43 : v 43 := u4x0 (d1645 v h) b47 b77 b62
  have b8 : v 8 := u4x2 (d3247 v h) (neg2 b43) (neg2 b49) (neg2 b48)
  have b35 : v 35 := u13x0 (d3130 v h) (neg2 b49) (neg2 b43) b7 (neg2 b6) (neg2 b89) (neg2 b65) b66 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8)
  have b74 : ¬ v 74 := u5x0 (d1946 v h) (neg2 b92) (neg2 b89) (neg2 b8) (neg2 b6)
  have b72 : v 72 := u12x0 (d3125 v h) (neg2 b35) (neg2 b43) (neg2 b49) b74 (neg2 b6) b66 b62 (neg2 b33) (neg2 b92) b63 (neg2 b8)
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b39 : ¬ v 39 := u3x1 (d1821 v h) (neg2 b36) (neg2 b8)
  have b42 : ¬ v 42 := u4x1 h.g3.c531 (neg2 b36) (neg2 b43) (neg2 b49)
  have b41 : ¬ v 41 := u4x1 h.g3.c530 (neg2 b36) (neg2 b43) (neg2 b48)
  exact u4x4 h.g6.c1119 b39 (neg2 b72) b41 b42

theorem d3586 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 46 ∨ ¬ v 8 ∨ ¬ v 6 ∨ ¬ v 88 ∨ ¬ v 5 ∨ v 66 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b38 : ¬ v 38 := u8x0 (d2276 v h) b72 (neg2 b8) (neg2 b92) (neg2 b13) (neg2 b5) (neg2 b6) b66
  have b73 : ¬ v 73 := u3x1 h.g7.c1409 (neg2 b88) b38
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b39 : v 39 := u3x2 h.g8.c1442 (neg2 b92) (neg2 b74)
  have b41 : v 41 := u4x2 h.g5.c1082 b38 b63 (neg2 b74)
  exact u4x4 h.g3.c542 (neg2 b39) (neg2 b41) (neg2 b46) (neg2 b48)

theorem d3587 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 66 ∨ ¬ v 49 ∨ ¬ v 59 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b5 : v 5 := u3x0 (d3526 v h) b89 (neg2 b60)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b45 : ¬ v 45 := u4x2 h.g0.c120 (neg2 b5) (neg2 b13) (neg2 b49)
  have b6 : v 6 := u3x2 h.g7.c1406 (neg2 b88) (neg2 b59)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b8 : v 8 := u3x2 (d1869 v h) (neg2 b59) b14
  have b46 : v 46 := u3x2 h.g8.c1443 (neg2 b92) (neg2 b77)
  have b72 : v 72 := u9x0 (d3586 v h) (neg2 b46) (neg2 b8) (neg2 b6) (neg2 b88) (neg2 b5) b66 b63 (neg2 b60)
  have b69 : ¬ v 69 := u2x0 (d3285 v h) (neg2 b72)
  have b31 : v 31 := u7x0 (d3409 v h) (neg2 b46) (neg2 b88) (neg2 b92) b69 b63 (neg2 b48)
  have b32 : ¬ v 32 := u5x2 (d2254 v h) (neg2 b59) (neg2 b60) (neg2 b31) (neg2 b88)
  exact u7x7 (d2277 v h) b32 (neg2 b92) (neg2 b13) (neg2 b5) (neg2 b88) b69 b66

theorem d3588 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 61 ∨ ¬ v 13 ∨ v 66 ∨ ¬ v 89 ∨ v 62 ∨ ¬ v 92 ∨ ¬ v 32 ∨ ¬ v 49 ∨ ¬ v 47 ∨ ¬ v 31 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b78 : v 78 := u13x0 (d2981 v h) b66 (neg2 b14) (neg2 b32) (neg2 b31) b61 (neg2 b92) (neg2 b49) (neg2 b47) (neg2 b89) (neg2 b13) b63 b62
  have b72 : ¬ v 72 := u2x1 (d1616 v h) (neg2 b78)
  have b39 : v 39 := u8x0 (d3026 v h) b72 (neg2 b14) (neg2 b49) b66 (neg2 b47) (neg2 b92) b62
  have b38 : ¬ v 38 := u4x2 h.g2.c474 (neg2 b31) (neg2 b32) (neg2 b39)
  have b74 : ¬ v 74 := u3x1 h.g7.c1417 (neg2 b89) b38
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b42 : v 42 := u4x3 h.g5.c1080 b38 b63 (neg2 b73)
  exact u6x6 (d2968 v h) (neg2 b42) (neg2 b14) (neg2 b73) (neg2 b49) (neg2 b47) b62

theorem d3589 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 47 ∨ v 66 ∨ ¬ v 49 ∨ ¬ v 59 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b89 : v 89 := u6x0 (d3587 v h) b66 (neg2 b49) (neg2 b59) b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b14 : v 14 := u4x3 h.g3.c702 b6 b63 (neg2 b59)
  exact u12x12 (d3588 v h) (neg2 b14) b61 (neg2 b13) b66 (neg2 b89) b62 (neg2 b92) (neg2 b32) (neg2 b49) (neg2 b47) (neg2 b31) b63

theorem d3590 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b59 : v 59 := u4x0 (d3578 v h) (neg2 b33) b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b89 : v 89 := u6x0 (d3587 v h) b66 (neg2 b49) (neg2 b59) b63 (neg2 b60)
  have b47 : v 47 := u7x1 (d3585 v h) (neg2 b89) b66 (neg2 b49) (neg2 b33) b63 (neg2 b60)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b32 : v 32 := u6x2 (d3424 v h) (neg2 b47) (neg2 b49) (neg2 b33) b66 (neg2 b48)
  have b31 : v 31 := u4x0 h.g5.c975 b63 b34 b35
  have b6 : v 6 := u9x0 (d3589 v h) (neg2 b31) (neg2 b32) (neg2 b47) b66 (neg2 b49) (neg2 b59) b63 (neg2 b60)
  have b8 : ¬ v 8 := u10x9 (d3132 v h) (neg2 b49) (neg2 b47) (neg2 b6) (neg2 b89) b66 b62 (neg2 b33) (neg2 b92) b63
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  exact u12x12 (d3588 v h) (neg2 b14) b61 (neg2 b13) b66 (neg2 b89) b62 (neg2 b92) (neg2 b32) (neg2 b49) (neg2 b47) (neg2 b31) b63

theorem d3591 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 31 ∨ ¬ v 54 ∨ ¬ v 89 ∨ ¬ v 66 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b59 : v 59 := u4x0 (d3578 v h) (neg2 b33) b63 (neg2 b60)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b68 : v 68 := u3x1 (d1849 v h) (neg2 b60) b7
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b6 : ¬ v 6 := u3x2 (d1808 v h) (neg2 b22) (neg2 b24)
  have b14 : v 14 := u4x3 h.g3.c702 b6 b63 (neg2 b59)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b73 : ¬ v 73 := u10x1 (d3472 v h) (neg2 b31) b39 (neg2 b54) (neg2 b33) (neg2 b14) b78 (neg2 b89) b62 b63
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d3592 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 45 ∨ ¬ v 46 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b38 : ¬ v 38 := u4x0 h.g3.c537 (neg2 b39) (neg2 b45) (neg2 b46)
  have b41 : ¬ v 41 := u4x1 h.g3.c542 (neg2 b39) (neg2 b46) (neg2 b48)
  have b42 : ¬ v 42 := u4x1 h.g3.c543 (neg2 b39) (neg2 b46) (neg2 b49)
  exact u4x4 h.g5.c1083 b38 b63 b41 b42

theorem d3593 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 47 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b66 : v 66 := u5x0 (d3590 v h) (neg2 b49) (neg2 b33) b63 (neg2 b60)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b59 : v 59 := u4x0 (d3578 v h) (neg2 b33) b63 (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b68 : v 68 := u3x1 (d1849 v h) (neg2 b60) b7
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b61 : ¬ v 61 := u4x2 (d3135 v h) (neg2 b89) (neg2 b22) (neg2 b68)
  have b6 : ¬ v 6 := u3x2 (d1808 v h) (neg2 b22) (neg2 b24)
  have b76 : ¬ v 76 := u4x2 h.g6.c1177 b44 b47 b61
  have b14 : v 14 := u4x3 h.g3.c702 b6 b63 (neg2 b59)
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b46 : v 46 := u3x2 h.g8.c1443 (neg2 b92) (neg2 b77)
  have b45 : v 45 := u3x2 h.g7.c1418 (neg2 b89) (neg2 b77)
  have b54 : v 54 := u10x0 (d3474 v h) (neg2 b14) (neg2 b45) (neg2 b24) b78 (neg2 b22) (neg2 b89) b62 b63 (neg2 b48)
  have b39 : ¬ v 39 := u6x0 (d3592 v h) (neg2 b45) (neg2 b46) (neg2 b49) b63 (neg2 b48)
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b31 : ¬ v 31 := u8x1 (d3591 v h) b39 (neg2 b54) (neg2 b89) (neg2 b66) (neg2 b33) b63 (neg2 b60)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b38 : v 38 := u7x1 (d3022 v h) (neg2 b73) (neg2 b35) (neg2 b14) (neg2 b33) b63 b62
  have b42 : ¬ v 42 := u6x0 (d2991 v h) (neg2 b14) (neg2 b73) (neg2 b35) (neg2 b33) b62
  have b56 : ¬ v 56 := u4x3 h.g3.c524 (neg2 b33) (neg2 b35) (neg2 b54)
  have b40 : v 40 := u4x1 h.g6.c1125 b39 (neg2 b73) b42
  have b52 : v 52 := u5x0 (d2004 v h) b56 (neg2 b89) b63 b78
  exact u4x4 h.g3.c559 (neg2 b38) (neg2 b40) (neg2 b52) (neg2 b54)

theorem d3594 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b66 : v 66 := u5x0 (d3590 v h) (neg2 b49) (neg2 b33) b63 (neg2 b60)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b59 : v 59 := u4x0 (d3578 v h) (neg2 b33) b63 (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b5 : v 5 := u3x0 (d3526 v h) b89 (neg2 b60)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b45 : ¬ v 45 := u4x2 h.g0.c120 (neg2 b5) (neg2 b13) (neg2 b49)
  have b6 : v 6 := u3x2 h.g7.c1406 (neg2 b88) (neg2 b59)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b8 : v 8 := u3x2 (d1869 v h) (neg2 b59) b14
  have b46 : v 46 := u3x2 h.g8.c1443 (neg2 b92) (neg2 b77)
  have b31 : v 31 := u7x0 (d3409 v h) (neg2 b46) (neg2 b88) (neg2 b92) b69 b63 (neg2 b48)
  have b39 : v 39 := u8x0 (d3543 v h) b72 (neg2 b31) (neg2 b88) (neg2 b5) (neg2 b33) b63 (neg2 b60)
  have b38 : ¬ v 38 := u4x2 h.g0.c222 (neg2 b6) (neg2 b8) (neg2 b39)
  have b41 : ¬ v 41 := u4x1 h.g3.c542 (neg2 b39) (neg2 b46) (neg2 b48)
  have b42 : ¬ v 42 := u4x1 h.g3.c543 (neg2 b39) (neg2 b46) (neg2 b49)
  exact u4x4 h.g5.c1083 b38 b63 b41 b42

theorem d3595 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b59 : v 59 := u4x0 (d3578 v h) (neg2 b33) b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b68 : v 68 := u3x1 (d1849 v h) (neg2 b60) b7
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b66 : v 66 := u5x0 (d3590 v h) (neg2 b49) (neg2 b33) b63 (neg2 b60)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b89 : v 89 := u5x0 (d3594 v h) (neg2 b49) (neg2 b33) b63 (neg2 b60)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b61 : ¬ v 61 := u4x2 (d3135 v h) (neg2 b89) (neg2 b22) (neg2 b68)
  have b47 : v 47 := u6x1 (d3593 v h) (neg2 b89) (neg2 b49) (neg2 b33) b63 (neg2 b60)
  have b6 : ¬ v 6 := u3x2 (d1808 v h) (neg2 b22) (neg2 b24)
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b54 : ¬ v 54 := u8x1 (d3185 v h) (neg2 b49) (neg2 b47) (neg2 b89) b69 b78 (neg2 b33) b63
  have b14 : v 14 := u4x3 h.g3.c702 b6 b63 (neg2 b59)
  have b31 : v 31 := u5x0 (d1998 v h) (neg2 b89) b35 b69 b63
  have b39 : ¬ v 39 := u16x2 (d3046 v h) (neg2 b14) b54 (neg2 b49) b78 b72 (neg2 b23) (neg2 b22) (neg2 b47) (neg2 b24) (neg2 b89) b63 b61 (neg2 b92) b7 b62
  exact u10x10 (d2972 v h) b39 b72 b61 (neg2 b92) (neg2 b31) (neg2 b33) (neg2 b49) (neg2 b47) (neg2 b13) b63

theorem d3596 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 35 ∨ v 6 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b59 : v 59 := u4x0 (d3578 v h) (neg2 b33) b63 (neg2 b60)
  have b14 : v 14 := u4x3 h.g3.c702 b6 b63 (neg2 b59)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b49 : ¬ v 49 := u4x0 (d3595 v h) (neg2 b33) b63 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b69 : v 69 := u5x3 (d1998 v h) b31 (neg2 b89) b35 b63
  have b19 : v 19 := u6x1 (d3037 v h) b35 b31 (neg2 b89) (neg2 b65) b63
  have b64 : v 64 := u4x2 h.g5.c969 b31 b63 b35
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b75 : ¬ v 75 := u2x1 (d2864 v h) (neg2 b69)
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b54 : v 54 := u7x0 (d3579 v h) (neg2 b69) (neg2 b45) (neg2 b14) (neg2 b89) b63 (neg2 b60)
  have b39 : v 39 := u12x0 (d3451 v h) (neg2 b54) (neg2 b19) (neg2 b34) (neg2 b64) b72 (neg2 b14) (neg2 b33) (neg2 b92) b66 (neg2 b65) b62
  have b38 : ¬ v 38 := u4x0 h.g3.c537 (neg2 b39) (neg2 b45) (neg2 b46)
  have b41 : ¬ v 41 := u4x1 h.g3.c542 (neg2 b39) (neg2 b46) (neg2 b48)
  have b40 : ¬ v 40 := u4x3 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39)
  have b42 : v 42 := u4x3 h.g5.c1083 b38 b63 b41
  have b37 : v 37 := u4x0 h.g5.c1072 b40 b41 b61
  exact u3x3 (d1788 v h) (neg2 b37) (neg2 b42) (neg2 b13)

theorem d3597 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 32 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b49 : ¬ v 49 := u4x0 (d3595 v h) (neg2 b33) b63 (neg2 b60)
  have b64 : v 64 := u4x2 h.g6.c1185 b45 b63 b49
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b44 : ¬ v 44 := u8x2 (d3546 v h) (neg2 b18) (neg2 b32) b66 b49 (neg2 b64) (neg2 b33) (neg2 b60)
  exact u2x2 (d1883 v h) (neg2 b75) b44

theorem d3598 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 6 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : ¬ v 49 := u4x0 (d3595 v h) (neg2 b33) b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b31 : v 31 := u8x0 (d3596 v h) b35 b6 b66 (neg2 b89) (neg2 b33) b63 (neg2 b60)
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b32 : v 32 := u5x0 (d3041 v h) b35 b69 b66 (neg2 b92)
  have b45 : v 45 := u7x0 (d3597 v h) (neg2 b32) b66 (neg2 b89) (neg2 b33) b63 (neg2 b60)
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b46 : ¬ v 46 := u4x3 h.g2.c495 (neg2 b31) (neg2 b32) (neg2 b45)
  exact u5x5 (d3320 v h) b46 b75 (neg2 b92) b49 b66

theorem d3599 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 6 ∨ v 47 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b35 : v 35 := u7x0 (d3598 v h) b6 b66 (neg2 b89) (neg2 b33) b63 (neg2 b60)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b49 : ¬ v 49 := u4x0 (d3595 v h) (neg2 b33) b63 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b64 : v 64 := u4x2 h.g6.c1185 b45 b63 b49
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b43 : v 43 := u4x0 (d1645 v h) b47 b77 b62
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b39 : v 39 := u8x0 (d3561 v h) b72 (neg2 b35) b61 (neg2 b44) b66 (neg2 b33) (neg2 b60)
  have b54 : ¬ v 54 := u8x0 (d2852 v h) (neg2 b19) b78 (neg2 b35) b66 (neg2 b18) (neg2 b92) (neg2 b33)
  have b40 : ¬ v 40 := u5x3 (d2557 v h) (neg2 b65) (neg2 b39) (neg2 b64) (neg2 b75)
  have b73 : ¬ v 73 := u5x1 (d2508 v h) b40 b61 b62 (neg2 b75)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b38 : v 38 := u3x2 h.g7.c1417 (neg2 b89) (neg2 b74)
  have b80 : ¬ v 80 := u5x0 (d3060 v h) (neg2 b38) (neg2 b39) (neg2 b89) (neg2 b92)
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b50 : v 50 := u4x0 (d1595 v h) b62 b80 b54
  have b51 : v 51 := u4x0 h.g7.c1285 b54 (neg2 b79) b61
  exact u4x4 h.g3.c568 (neg2 b43) (neg2 b44) (neg2 b50) (neg2 b51)

theorem d3600 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 47 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b49 : ¬ v 49 := u4x0 (d3595 v h) (neg2 b33) b63 (neg2 b60)
  have b59 : v 59 := u4x0 (d3578 v h) (neg2 b33) b63 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b14 : v 14 := u4x3 h.g3.c702 b6 b63 (neg2 b59)
  have b35 : v 35 := u7x0 (d3598 v h) b6 b66 (neg2 b89) (neg2 b33) b63 (neg2 b60)
  have b45 : v 45 := u8x0 (d3599 v h) b6 b47 b66 (neg2 b89) (neg2 b33) b63 (neg2 b60)
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b16 : v 16 := u14x6 (d3454 v h) b75 (neg2 b35) (neg2 b14) b61 (neg2 b33) b49 (neg2 b18) (neg2 b92) b66 (neg2 b89) b62 b63 (neg2 b48)
  have b72 : v 72 := u11x2 (d3033 v h) (neg2 b14) (neg2 b35) (neg2 b45) (neg2 b46) b66 (neg2 b33) (neg2 b89) b63 (neg2 b92) b62
  have b20 : ¬ v 20 := u4x1 h.g1.c353 (neg2 b18) (neg2 b46) (neg2 b48)
  have b15 : ¬ v 15 := u3x1 (d1605 v h) (neg2 b72) (neg2 b16)
  have b78 : ¬ v 78 := u2x0 (d1616 v h) (neg2 b72)
  have b19 : v 19 := u4x1 h.g4.c775 b15 b20 b62
  have b54 : ¬ v 54 := u8x0 (d2852 v h) (neg2 b19) b78 (neg2 b35) b66 (neg2 b18) (neg2 b92) (neg2 b33)
  have b52 : v 52 := u7x0 (d2996 v h) b54 b78 (neg2 b14) (neg2 b89) b63 b62
  have b55 : ¬ v 55 := u4x3 h.g3.c581 (neg2 b45) (neg2 b48) (neg2 b52)
  have b53 : ¬ v 53 := u4x3 h.g3.c579 (neg2 b45) (neg2 b46) (neg2 b52)
  have b50 : v 50 := u4x0 h.g6.c1261 b54 b55 b62
  have b56 : v 56 := u4x3 h.g7.c1344 b53 b54 b55
  exact u3x3 (d1836 v h) (neg2 b56) (neg2 b14) (neg2 b50)

theorem d3601 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 35 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : ¬ v 49 := u4x0 (d3595 v h) (neg2 b33) b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b32 : ¬ v 32 := u7x1 (d3597 v h) b45 b66 (neg2 b89) (neg2 b33) b63 (neg2 b60)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  exact u5x5 (d3041 v h) b32 b35 b69 b66 (neg2 b92)

theorem d3602 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 6 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b68 : v 68 := u3x1 (d1849 v h) (neg2 b60) b7
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b49 : ¬ v 49 := u4x0 (d3595 v h) (neg2 b33) b63 (neg2 b60)
  have b59 : v 59 := u4x0 (d3578 v h) (neg2 b33) b63 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b45 : v 45 := u7x0 (d3601 v h) b35 b66 (neg2 b89) (neg2 b33) b63 (neg2 b60)
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b27 : ¬ v 27 := u4x1 h.g2.c434 (neg2 b24) (neg2 b45) (neg2 b48)
  have b8 : ¬ v 8 := u6x5 (d2450 v h) (neg2 b6) b49 (neg2 b45) (neg2 b92) b66
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b26 : v 26 := u4x1 h.g4.c857 b22 b27 (neg2 b68)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b31 : ¬ v 31 := u4x2 h.g1.c391 (neg2 b24) (neg2 b26) (neg2 b33)
  have b69 : v 69 := u5x3 (d1998 v h) b31 (neg2 b89) b35 b63
  have b19 : v 19 := u6x1 (d3037 v h) b35 b31 (neg2 b89) (neg2 b65) b63
  have b64 : v 64 := u4x2 h.g5.c969 b31 b63 b35
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b54 : v 54 := u7x0 (d3579 v h) (neg2 b69) (neg2 b45) (neg2 b14) (neg2 b89) b63 (neg2 b60)
  have b39 : v 39 := u12x0 (d3451 v h) (neg2 b54) (neg2 b19) (neg2 b34) (neg2 b64) b72 (neg2 b14) (neg2 b33) (neg2 b92) b66 (neg2 b65) b62
  have b38 : ¬ v 38 := u4x0 h.g3.c537 (neg2 b39) (neg2 b45) (neg2 b46)
  have b40 : ¬ v 40 := u4x3 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39)
  have b41 : ¬ v 41 := u4x1 h.g3.c542 (neg2 b39) (neg2 b46) (neg2 b48)
  have b42 : v 42 := u4x3 h.g5.c1083 b38 b63 b41
  have b37 : v 37 := u4x0 h.g5.c1072 b40 b41 b61
  exact u3x3 (d1788 v h) (neg2 b37) (neg2 b42) (neg2 b13)

theorem d3603 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 54 ∨ ¬ v 75 ∨ ¬ v 64 ∨ ¬ v 6 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b35 : v 35 := u7x0 (d3602 v h) (neg2 b6) b66 (neg2 b89) (neg2 b33) b63 (neg2 b60)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b39 : v 39 := u8x1 (d2988 v h) b72 (neg2 b14) (neg2 b35) b66 (neg2 b33) (neg2 b92) b62
  have b52 : v 52 := u7x0 (d2996 v h) b54 b78 (neg2 b14) (neg2 b89) b63 b62
  have b40 : ¬ v 40 := u5x3 (d2557 v h) (neg2 b65) (neg2 b39) (neg2 b64) (neg2 b75)
  have b56 : ¬ v 56 := u4x3 h.g1.c267 (neg2 b6) (neg2 b14) (neg2 b52)
  have b50 : ¬ v 50 := u3x2 (d1832 v h) (neg2 b52) (neg2 b6)
  have b53 : v 53 := u5x0 (d2415 v h) b56 b78 b66 (neg2 b92)
  have b55 : v 55 := u4x2 h.g6.c1263 b50 b54 b56
  have b38 : ¬ v 38 := u4x0 h.g3.c558 (neg2 b39) (neg2 b52) (neg2 b53)
  have b36 : v 36 := u6x1 (d2137 v h) b40 (neg2 b53) (neg2 b55) b62 (neg2 b92)
  have b41 : ¬ v 41 := u4x1 h.g3.c563 (neg2 b39) (neg2 b53) (neg2 b55)
  have b42 : ¬ v 42 := u3x1 (d1824 v h) (neg2 b36) (neg2 b14)
  exact u4x4 h.g5.c1083 b38 b63 b41 b42

theorem d3604 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 47 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : v 6 := u7x0 (d3600 v h) b47 b66 (neg2 b89) (neg2 b33) b63 (neg2 b60)
  have b35 : v 35 := u7x0 (d3602 v h) (neg2 b6) b66 (neg2 b89) (neg2 b33) b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b49 : ¬ v 49 := u4x0 (d3595 v h) (neg2 b33) b63 (neg2 b60)
  have b59 : v 59 := u4x0 (d3578 v h) (neg2 b33) b63 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b64 : v 64 := u4x2 h.g6.c1185 b45 b63 b49
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b43 : v 43 := u4x0 (d1645 v h) b47 b77 b62
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b54 : ¬ v 54 := u8x0 (d2852 v h) (neg2 b19) b78 (neg2 b35) b66 (neg2 b18) (neg2 b92) (neg2 b33)
  have b14 : ¬ v 14 := u10x0 (d3603 v h) b54 (neg2 b75) (neg2 b64) (neg2 b6) b66 (neg2 b89) (neg2 b33) b63 (neg2 b60)
  have b8 : v 8 := u3x2 (d1869 v h) (neg2 b59) b14
  have b74 : ¬ v 74 := u5x0 (d1946 v h) (neg2 b92) (neg2 b89) (neg2 b8) (neg2 b6)
  have b50 : v 50 := u8x0 (d3115 v h) b54 (neg2 b6) (neg2 b89) b7 b62 (neg2 b92) (neg2 b8)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b55 : ¬ v 55 := u4x3 h.g3.c572 (neg2 b43) (neg2 b48) (neg2 b50)
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b42 : v 42 := u8x0 (d3122 v h) (neg2 b73) b72 (neg2 b6) b66 (neg2 b92) b63 (neg2 b8)
  have b56 : v 56 := u4x3 h.g7.c1344 b53 b54 b55
  have b40 : ¬ v 40 := u4x2 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b42)
  have b36 : ¬ v 36 := u4x0 h.g3.c552 (neg2 b42) (neg2 b50) (neg2 b56)
  exact u4x4 h.g5.c1042 b36 b40 (neg2 b73) b62

theorem d3605 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b49 : ¬ v 49 := u4x0 (d3595 v h) (neg2 b33) b63 (neg2 b60)
  have b59 : v 59 := u4x0 (d3578 v h) (neg2 b33) b63 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b6 : v 6 := u7x0 (d3600 v h) b47 b66 (neg2 b89) (neg2 b33) b63 (neg2 b60)
  have b35 : v 35 := u7x0 (d3602 v h) (neg2 b6) b66 (neg2 b89) (neg2 b33) b63 (neg2 b60)
  have b45 : v 45 := u7x0 (d3604 v h) b47 b66 (neg2 b89) (neg2 b33) b63 (neg2 b60)
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b8 : ¬ v 8 := u6x5 (d2450 v h) (neg2 b6) b49 (neg2 b45) (neg2 b92) b66
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b72 : v 72 := u11x2 (d3033 v h) (neg2 b14) (neg2 b35) (neg2 b45) (neg2 b46) b66 (neg2 b33) (neg2 b89) b63 (neg2 b92) b62
  have b20 : ¬ v 20 := u4x1 h.g1.c353 (neg2 b18) (neg2 b46) (neg2 b48)
  have b16 : v 16 := u14x6 (d3454 v h) b75 (neg2 b35) (neg2 b14) b61 (neg2 b33) b49 (neg2 b18) (neg2 b92) b66 (neg2 b89) b62 b63 (neg2 b48)
  have b78 : ¬ v 78 := u2x0 (d1616 v h) (neg2 b72)
  have b15 : ¬ v 15 := u3x1 (d1605 v h) (neg2 b72) (neg2 b16)
  have b19 : v 19 := u4x1 h.g4.c775 b15 b20 b62
  have b54 : ¬ v 54 := u8x0 (d2852 v h) (neg2 b19) b78 (neg2 b35) b66 (neg2 b18) (neg2 b92) (neg2 b33)
  have b52 : v 52 := u7x0 (d2996 v h) b54 b78 (neg2 b14) (neg2 b89) b63 b62
  have b56 : ¬ v 56 := u4x3 h.g1.c267 (neg2 b6) (neg2 b14) (neg2 b52)
  have b53 : ¬ v 53 := u4x3 h.g3.c579 (neg2 b45) (neg2 b46) (neg2 b52)
  exact u5x5 (d2415 v h) b53 b56 b78 b66 (neg2 b92)

theorem d3606 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 66 ∨ ¬ v 60 ∨ ¬ v 89 ∨ ¬ v 33 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u7x1 (d3598 v h) b35 b66 (neg2 b89) (neg2 b33) b63 (neg2 b60)
  exact u7x7 (d3602 v h) b35 (neg2 b6) b66 (neg2 b89) (neg2 b33) b63 (neg2 b60)

theorem d3607 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 61 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : v 35 := u6x0 (d3606 v h) b66 (neg2 b60) (neg2 b89) (neg2 b33) b63
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b49 : ¬ v 49 := u4x0 (d3595 v h) (neg2 b33) b63 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b64 : v 64 := u4x2 h.g6.c1185 b45 b63 b49
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b39 : v 39 := u8x0 (d3561 v h) b72 (neg2 b35) b61 (neg2 b44) b66 (neg2 b33) (neg2 b60)
  have b54 : ¬ v 54 := u8x0 (d2852 v h) (neg2 b19) b78 (neg2 b35) b66 (neg2 b18) (neg2 b92) (neg2 b33)
  have b40 : ¬ v 40 := u5x3 (d2557 v h) (neg2 b65) (neg2 b39) (neg2 b64) (neg2 b75)
  have b73 : ¬ v 73 := u5x1 (d2508 v h) b40 b61 b62 (neg2 b75)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b38 : v 38 := u3x2 h.g7.c1417 (neg2 b89) (neg2 b74)
  have b80 : ¬ v 80 := u5x0 (d3060 v h) (neg2 b38) (neg2 b39) (neg2 b89) (neg2 b92)
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b50 : v 50 := u4x0 (d1595 v h) b62 b80 b54
  have b51 : v 51 := u4x0 h.g7.c1285 b54 (neg2 b79) b61
  exact u4x4 h.g3.c568 (neg2 b43) (neg2 b44) (neg2 b50) (neg2 b51)

theorem d3608 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b35 : v 35 := u6x0 (d3606 v h) b66 (neg2 b60) (neg2 b89) (neg2 b33) b63
  have b47 : v 47 := u6x0 (d3605 v h) b66 (neg2 b89) (neg2 b33) b63 (neg2 b60)
  have b49 : ¬ v 49 := u4x0 (d3595 v h) (neg2 b33) b63 (neg2 b60)
  have b59 : v 59 := u4x0 (d3578 v h) (neg2 b33) b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b14 : v 14 := u4x3 h.g3.c702 b6 b63 (neg2 b59)
  have b45 : v 45 := u7x0 (d3607 v h) b61 b66 (neg2 b89) (neg2 b33) b63 (neg2 b60)
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b46 : ¬ v 46 := u12x2 (d3038 v h) (neg2 b14) (neg2 b35) (neg2 b45) b66 (neg2 b47) (neg2 b33) (neg2 b89) b63 (neg2 b92) b7 b62
  exact u5x5 (d3320 v h) b46 b75 (neg2 b92) b49 b66

theorem d3609 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u6x0 (d3608 v h) b66 (neg2 b89) (neg2 b33) b63 (neg2 b60)
  have b35 : v 35 := u6x0 (d3606 v h) b66 (neg2 b60) (neg2 b89) (neg2 b33) b63
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b49 : ¬ v 49 := u4x0 (d3595 v h) (neg2 b33) b63 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b64 : v 64 := u4x2 h.g6.c1185 b45 b63 b49
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b61 : v 61 := u7x1 (d3607 v h) b45 b66 (neg2 b89) (neg2 b33) b63 (neg2 b60)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b8 : v 8 := u3x2 h.g8.c1439 (neg2 b92) (neg2 b61)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b74 : ¬ v 74 := u5x0 (d1946 v h) (neg2 b92) (neg2 b89) (neg2 b8) (neg2 b6)
  have b54 : ¬ v 54 := u8x0 (d2852 v h) (neg2 b19) b78 (neg2 b35) b66 (neg2 b18) (neg2 b92) (neg2 b33)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b50 : v 50 := u8x0 (d3115 v h) b54 (neg2 b6) (neg2 b89) b7 b62 (neg2 b92) (neg2 b8)
  have b42 : v 42 := u8x0 (d3122 v h) (neg2 b73) b72 (neg2 b6) b66 (neg2 b92) b63 (neg2 b8)
  have b55 : ¬ v 55 := u4x3 h.g3.c572 (neg2 b43) (neg2 b48) (neg2 b50)
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b40 : ¬ v 40 := u4x2 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b42)
  have b56 : v 56 := u4x3 h.g7.c1344 b53 b54 b55
  have b36 : v 36 := u4x0 h.g5.c1042 b40 (neg2 b73) b62
  exact u4x4 h.g3.c552 (neg2 b36) (neg2 b42) (neg2 b50) (neg2 b56)

theorem d3610 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 89 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b68 : v 68 := u3x1 (d1849 v h) (neg2 b60) b7
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b47 : v 47 := u6x0 (d3605 v h) b66 (neg2 b89) (neg2 b33) b63 (neg2 b60)
  have b6 : v 6 := u6x0 (d3608 v h) b66 (neg2 b89) (neg2 b33) b63 (neg2 b60)
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  have b45 : v 45 := u6x0 (d3609 v h) b66 (neg2 b89) (neg2 b33) b63 (neg2 b60)
  have b27 : ¬ v 27 := u4x1 h.g2.c434 (neg2 b24) (neg2 b45) (neg2 b48)
  have b26 : ¬ v 26 := u4x1 h.g2.c433 (neg2 b24) (neg2 b45) (neg2 b47)
  exact u4x4 h.g4.c857 b22 b26 b27 (neg2 b68)

theorem d3611 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 89 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b66 : v 66 := u5x0 (d3610 v h) (neg2 b89) (neg2 b33) b63 (neg2 b60)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b49 : ¬ v 49 := u4x0 (d3595 v h) (neg2 b33) b63 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b59 : v 59 := u4x0 (d3578 v h) (neg2 b33) b63 (neg2 b60)
  have b68 : v 68 := u3x1 (d1849 v h) (neg2 b60) b7
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b6 : ¬ v 6 := u3x2 (d1808 v h) (neg2 b22) (neg2 b24)
  have b14 : v 14 := u4x3 h.g3.c702 b6 b63 (neg2 b59)
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  have b54 : v 54 := u10x0 (d3474 v h) (neg2 b14) (neg2 b45) (neg2 b24) b78 (neg2 b22) (neg2 b89) b62 b63 (neg2 b48)
  have b46 : v 46 := u10x0 (d3471 v h) (neg2 b54) (neg2 b33) b49 (neg2 b92) b75 b78 (neg2 b89) b63 (neg2 b48)
  have b61 : ¬ v 61 := u4x2 (d3135 v h) (neg2 b89) (neg2 b22) (neg2 b68)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b52 : ¬ v 52 := u4x2 h.g2.c517 (neg2 b31) (neg2 b33) (neg2 b54)
  have b39 : v 39 := u8x0 (d3591 v h) (neg2 b31) (neg2 b54) (neg2 b89) (neg2 b66) (neg2 b33) b63 (neg2 b60)
  have b38 : ¬ v 38 := u4x0 h.g3.c537 (neg2 b39) (neg2 b45) (neg2 b46)
  have b41 : ¬ v 41 := u4x1 h.g3.c542 (neg2 b39) (neg2 b46) (neg2 b48)
  have b74 : ¬ v 74 := u3x1 h.g7.c1417 (neg2 b89) b38
  have b42 : v 42 := u4x3 h.g5.c1083 b38 b63 b41
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b37 : ¬ v 37 := u3x0 (d1788 v h) (neg2 b42) (neg2 b13)
  have b40 : ¬ v 40 := u8x1 (d3001 v h) b52 (neg2 b42) (neg2 b14) b78 (neg2 b89) b63 b62
  exact u4x4 h.g5.c1069 b37 b40 (neg2 b73) b61

theorem d3612 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 89 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b66 : v 66 := u5x0 (d3610 v h) (neg2 b89) (neg2 b33) b63 (neg2 b60)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b59 : v 59 := u4x0 (d3578 v h) (neg2 b33) b63 (neg2 b60)
  have b68 : v 68 := u3x1 (d1849 v h) (neg2 b60) b7
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b6 : ¬ v 6 := u3x2 (d1808 v h) (neg2 b22) (neg2 b24)
  have b14 : v 14 := u4x3 h.g3.c702 b6 b63 (neg2 b59)
  have b49 : ¬ v 49 := u4x0 (d3595 v h) (neg2 b33) b63 (neg2 b60)
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  have b54 : v 54 := u10x0 (d3474 v h) (neg2 b14) (neg2 b45) (neg2 b24) b78 (neg2 b22) (neg2 b89) b62 b63 (neg2 b48)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b31 : ¬ v 31 := u5x0 (d3611 v h) (neg2 b89) (neg2 b33) b63 (neg2 b60)
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b56 : ¬ v 56 := u4x3 h.g3.c524 (neg2 b33) (neg2 b35) (neg2 b54)
  have b52 : v 52 := u5x0 (d2004 v h) b56 (neg2 b89) b63 b78
  have b38 : v 38 := u7x1 (d3022 v h) (neg2 b73) (neg2 b35) (neg2 b14) (neg2 b33) b63 b62
  have b42 : ¬ v 42 := u6x0 (d2991 v h) (neg2 b14) (neg2 b73) (neg2 b35) (neg2 b33) b62
  have b41 : ¬ v 41 := u4x1 h.g3.c539 (neg2 b38) (neg2 b45) (neg2 b48)
  have b36 : ¬ v 36 := u4x2 h.g2.c401 (neg2 b22) (neg2 b24) (neg2 b38)
  have b40 : ¬ v 40 := u4x1 h.g3.c559 (neg2 b38) (neg2 b52) (neg2 b54)
  exact u4x4 h.g5.c1047 b36 b40 b41 b42

theorem d3613 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b49 : ¬ v 49 := u4x0 (d3595 v h) (neg2 b33) b63 (neg2 b60)
  have b59 : v 59 := u4x0 (d3578 v h) (neg2 b33) b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b68 : v 68 := u3x1 (d1849 v h) (neg2 b60) b7
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b66 : v 66 := u5x0 (d3610 v h) (neg2 b89) (neg2 b33) b63 (neg2 b60)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b6 : ¬ v 6 := u3x2 (d1808 v h) (neg2 b22) (neg2 b24)
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  have b14 : v 14 := u4x3 h.g3.c702 b6 b63 (neg2 b59)
  have b54 : v 54 := u10x0 (d3474 v h) (neg2 b14) (neg2 b45) (neg2 b24) b78 (neg2 b22) (neg2 b89) b62 b63 (neg2 b48)
  have b46 : v 46 := u10x0 (d3471 v h) (neg2 b54) (neg2 b33) b49 (neg2 b92) b75 b78 (neg2 b89) b63 (neg2 b48)
  have b73 : ¬ v 73 := u5x0 (d3612 v h) (neg2 b89) (neg2 b33) b63 (neg2 b60)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b38 : v 38 := u3x2 h.g7.c1417 (neg2 b89) (neg2 b74)
  have b39 : v 39 := u3x2 h.g8.c1442 (neg2 b92) (neg2 b74)
  exact u4x4 h.g3.c537 (neg2 b38) (neg2 b39) (neg2 b45) (neg2 b46)

theorem d3614 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 35 ∨ v 66 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b59 : v 59 := u4x0 (d3578 v h) (neg2 b33) b63 (neg2 b60)
  have b89 : ¬ v 89 := u4x0 (d3613 v h) (neg2 b33) b63 (neg2 b60)
  have b5 : v 5 := u3x0 (d3526 v h) b89 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b6 : v 6 := u3x2 h.g7.c1406 (neg2 b88) (neg2 b59)
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b8 : v 8 := u3x2 (d1869 v h) (neg2 b59) b14
  have b49 : ¬ v 49 := u4x0 (d3595 v h) (neg2 b33) b63 (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b68 : v 68 := u3x1 (d1849 v h) (neg2 b60) b7
  have b38 : ¬ v 38 := u8x0 (d2276 v h) b72 (neg2 b8) (neg2 b92) (neg2 b13) (neg2 b5) (neg2 b6) b66
  have b46 : ¬ v 46 := u9x1 (d3586 v h) b72 (neg2 b8) (neg2 b6) (neg2 b88) (neg2 b5) b66 b63 (neg2 b60)
  have b73 : ¬ v 73 := u3x1 h.g7.c1409 (neg2 b88) b38
  have b75 : v 75 := u5x1 (d3320 v h) b46 (neg2 b92) b49 b66
  have b67 : v 67 := u4x2 h.g6.c1212 b46 b66 b49
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  have b39 : v 39 := u3x2 h.g8.c1442 (neg2 b92) (neg2 b74)
  have b41 : v 41 := u4x2 h.g5.c1082 b38 b63 (neg2 b74)
  have b32 : v 32 := u6x0 (d3545 v h) (neg2 b44) b66 (neg2 b88) (neg2 b5) (neg2 b60)
  have b31 : ¬ v 31 := u4x2 h.g1.c391 (neg2 b24) (neg2 b26) (neg2 b33)
  have b34 : ¬ v 34 := u4x1 h.g2.c479 (neg2 b32) (neg2 b39) (neg2 b41)
  exact u4x4 h.g5.c975 b31 b63 b34 b35

theorem d3615 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 66 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u4x0 (d3613 v h) (neg2 b33) b63 (neg2 b60)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b5 : v 5 := u3x0 (d3526 v h) b89 (neg2 b60)
  have b49 : ¬ v 49 := u4x0 (d3595 v h) (neg2 b33) b63 (neg2 b60)
  have b59 : v 59 := u4x0 (d3578 v h) (neg2 b33) b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b75 : ¬ v 75 := u2x1 (d2504 v h) (neg2 b72)
  have b69 : ¬ v 69 := u2x0 (d3285 v h) (neg2 b72)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b31 : v 31 := u7x0 (d3409 v h) (neg2 b46) (neg2 b88) (neg2 b92) b69 b63 (neg2 b48)
  have b32 : v 32 := u7x0 (d2277 v h) (neg2 b92) (neg2 b13) (neg2 b5) (neg2 b88) b69 b66
  exact u5x5 (d2254 v h) (neg2 b59) (neg2 b60) (neg2 b32) (neg2 b31) (neg2 b88)

theorem d3616 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b59 : v 59 := u4x0 (d3578 v h) (neg2 b33) b63 (neg2 b60)
  have b89 : ¬ v 89 := u4x0 (d3613 v h) (neg2 b33) b63 (neg2 b60)
  have b5 : v 5 := u3x0 (d3526 v h) b89 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b6 : v 6 := u3x2 h.g7.c1406 (neg2 b88) (neg2 b59)
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b8 : v 8 := u3x2 (d1869 v h) (neg2 b59) b14
  have b49 : ¬ v 49 := u4x0 (d3595 v h) (neg2 b33) b63 (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b72 : ¬ v 72 := u5x0 (d3615 v h) b66 (neg2 b33) b63 (neg2 b60)
  have b38 : ¬ v 38 := u8x0 (d2276 v h) b72 (neg2 b8) (neg2 b92) (neg2 b13) (neg2 b5) (neg2 b6) b66
  have b46 : ¬ v 46 := u9x1 (d3586 v h) b72 (neg2 b8) (neg2 b6) (neg2 b88) (neg2 b5) b66 b63 (neg2 b60)
  have b35 : v 35 := u6x1 (d3614 v h) b72 b66 (neg2 b33) b63 (neg2 b60)
  have b73 : ¬ v 73 := u3x1 h.g7.c1409 (neg2 b88) b38
  have b75 : v 75 := u5x1 (d3320 v h) b46 (neg2 b92) b49 b66
  have b31 : ¬ v 31 := u4x2 h.g0.c78 (neg2 b5) (neg2 b13) (neg2 b35)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b34 : v 34 := u5x1 (d3350 v h) b31 (neg2 b88) b69 b63
  have b32 : v 32 := u6x0 (d3545 v h) (neg2 b44) b66 (neg2 b88) (neg2 b5) (neg2 b60)
  exact u7x7 (d3173 v h) (neg2 b74) (neg2 b6) (neg2 b32) (neg2 b34) (neg2 b92) b63 (neg2 b8)

theorem d3617 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b66 : v 66 := u4x0 (d3616 v h) (neg2 b33) b63 (neg2 b60)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b59 : v 59 := u4x0 (d3578 v h) (neg2 b33) b63 (neg2 b60)
  have b89 : ¬ v 89 := u4x0 (d3613 v h) (neg2 b33) b63 (neg2 b60)
  have b5 : v 5 := u3x0 (d3526 v h) b89 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b6 : v 6 := u3x2 h.g7.c1406 (neg2 b88) (neg2 b59)
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b8 : v 8 := u3x2 (d1869 v h) (neg2 b59) b14
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b31 : v 31 := u7x0 (d3409 v h) (neg2 b46) (neg2 b88) (neg2 b92) b69 b63 (neg2 b48)
  have b39 : v 39 := u8x0 (d3543 v h) b72 (neg2 b31) (neg2 b88) (neg2 b5) (neg2 b33) b63 (neg2 b60)
  have b41 : ¬ v 41 := u4x1 h.g3.c542 (neg2 b39) (neg2 b46) (neg2 b48)
  have b38 : ¬ v 38 := u4x2 h.g0.c222 (neg2 b6) (neg2 b8) (neg2 b39)
  have b74 : ¬ v 74 := u4x3 h.g5.c1082 b38 b63 b41
  have b73 : ¬ v 73 := u3x1 h.g7.c1409 (neg2 b88) b38
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d3618 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b68 : v 68 := u3x1 (d1849 v h) (neg2 b60) b7
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b59 : v 59 := u4x0 (d3578 v h) (neg2 b33) b63 (neg2 b60)
  have b49 : ¬ v 49 := u4x0 (d3595 v h) (neg2 b33) b63 (neg2 b60)
  have b89 : ¬ v 89 := u4x0 (d3613 v h) (neg2 b33) b63 (neg2 b60)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b6 : v 6 := u3x2 h.g7.c1406 (neg2 b88) (neg2 b59)
  have b66 : v 66 := u4x0 (d3616 v h) (neg2 b33) b63 (neg2 b60)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x1 (d1808 v h) (neg2 b22) (neg2 b6)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b67 : ¬ v 67 := u4x2 h.g4.c890 b24 b63 (neg2 b68)
  have b46 : ¬ v 46 := u4x0 (d3617 v h) (neg2 b33) b63 (neg2 b60)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b47 : v 47 := u4x1 h.g6.c1230 b46 b67 b49
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b45 : v 45 := u4x0 h.g6.c1188 b63 (neg2 b76) b49
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  exact u5x5 (d3350 v h) b31 b34 (neg2 b88) b69 b63

theorem d3619 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 59 ∨ ¬ v 47 ∨ v 35 ∨ v 61 ∨ ¬ v 89 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b33 : ¬ v 33 := u3x0 (d3618 v h) b63 (neg2 b60)
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b69 : v 69 := u5x3 (d1998 v h) b31 (neg2 b89) b35 b63
  have b19 : v 19 := u6x1 (d3037 v h) b35 b31 (neg2 b89) (neg2 b65) b63
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b79 : ¬ v 79 := u7x0 (d2159 v h) b62 (neg2 b49) (neg2 b18) (neg2 b19) (neg2 b47) (neg2 b29)
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b53 : v 53 := u3x2 h.g8.c1444 (neg2 b92) (neg2 b80)
  have b54 : ¬ v 54 := u4x3 h.g1.c373 (neg2 b18) (neg2 b19) (neg2 b53)
  have b51 : v 51 := u4x0 h.g6.c1282 b54 b59 b61
  have b55 : v 55 := u4x2 h.g6.c1261 b50 b54 b62
  exact u4x4 h.g2.c514 (neg2 b30) (neg2 b34) (neg2 b51) (neg2 b55)

theorem d3620 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 47 ∨ v 35 ∨ v 6 ∨ ¬ v 89 ∨ ¬ v 49 ∨ v 66 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b33 : ¬ v 33 := u3x0 (d3618 v h) b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b68 : v 68 := u3x1 (d1849 v h) (neg2 b60) b7
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b34 : v 34 := u4x2 h.g5.c937 b29 b33 b62
  have b32 : v 32 := u5x0 (d3041 v h) b35 b69 b66 (neg2 b92)
  have b14 : ¬ v 14 := u12x0 (d3588 v h) b61 (neg2 b13) b66 (neg2 b89) b62 (neg2 b92) (neg2 b32) (neg2 b49) (neg2 b47) (neg2 b31) b63
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b8 : v 8 := u12x11 (d3051 v h) b14 (neg2 b49) (neg2 b31) (neg2 b47) b33 (neg2 b89) b63 b61 (neg2 b68) (neg2 b13) b62
  exact u4x4 h.g0.c206 (neg2 b8) (neg2 b12) (neg2 b32) (neg2 b34)

theorem d3621 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ v 72 ∨ v 35 ∨ v 6 ∨ ¬ v 89 ∨ ¬ v 49 ∨ v 66 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b33 : ¬ v 33 := u3x0 (d3618 v h) b63 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b31 : ¬ v 31 := u9x0 (d3620 v h) (neg2 b47) b35 b6 (neg2 b89) (neg2 b49) b66 b63 (neg2 b60)
  have b30 : v 30 := u5x1 (d3140 v h) b31 b6 b61 b33
  have b69 : v 69 := u5x3 (d1998 v h) b31 (neg2 b89) b35 b63
  have b19 : v 19 := u6x1 (d3037 v h) b35 b31 (neg2 b89) (neg2 b65) b63
  have b59 : v 59 := u9x1 (d3619 v h) b31 (neg2 b47) b35 b61 (neg2 b89) (neg2 b49) b63 (neg2 b60)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b14 : v 14 := u4x3 h.g3.c702 b6 b63 (neg2 b59)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b79 : ¬ v 79 := u7x0 (d2159 v h) b62 (neg2 b49) (neg2 b18) (neg2 b19) (neg2 b47) (neg2 b29)
  have b39 : v 39 := u8x0 (d3026 v h) b72 (neg2 b14) (neg2 b49) b66 (neg2 b47) (neg2 b92) b62
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b38 : ¬ v 38 := u5x1 (d3060 v h) (neg2 b80) (neg2 b39) (neg2 b89) (neg2 b92)
  have b74 : ¬ v 74 := u3x1 h.g7.c1417 (neg2 b89) b38
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b42 : ¬ v 42 := u6x0 (d2968 v h) (neg2 b14) (neg2 b73) (neg2 b49) (neg2 b47) b62
  exact u4x4 h.g5.c1080 b38 b63 (neg2 b73) b42

theorem d3622 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 35 ∨ v 6 ∨ ¬ v 89 ∨ ¬ v 49 ∨ v 66 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b43 : ¬ v 43 := u4x0 (d3267 v h) (neg2 b49) b6 (neg2 b48)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b33 : ¬ v 33 := u3x0 (d3618 v h) b63 (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b47 : ¬ v 47 := u9x0 (d3621 v h) b72 b35 b6 (neg2 b89) (neg2 b49) b66 b63 (neg2 b60)
  have b59 : v 59 := u4x2 h.g6.c1174 b44 b47 b61
  have b77 : v 77 := u4x2 (d1645 v h) b43 b47 b62
  have b14 : v 14 := u4x3 h.g3.c702 b6 b63 (neg2 b59)
  have b46 : v 46 := u3x2 h.g8.c1443 (neg2 b92) (neg2 b77)
  have b45 : v 45 := u3x2 h.g7.c1418 (neg2 b89) (neg2 b77)
  have b71 : ¬ v 71 := u5x0 (d1598 v h) (neg2 b45) (neg2 b89) (neg2 b46) (neg2 b92)
  have b52 : ¬ v 52 := u6x0 (d3582 v h) (neg2 b45) (neg2 b46) b66 (neg2 b49) (neg2 b48)
  have b39 : ¬ v 39 := u6x0 (d3592 v h) (neg2 b45) (neg2 b46) (neg2 b49) b63 (neg2 b48)
  have b30 : v 30 := u4x0 (d2979 v h) b71 b61 b33
  have b42 : v 42 := u5x1 (d2396 v h) b39 b66 b72 (neg2 b92)
  have b40 : v 40 := u9x4 (d2408 v h) (neg2 b48) b87 (neg2 b42) b61 (neg2 b49) b47 (neg2 b14) (neg2 b92)
  have b78 : v 78 := u8x4 (d3001 v h) b52 (neg2 b40) (neg2 b42) (neg2 b14) (neg2 b89) b63 b62
  have b29 : ¬ v 29 := u3x2 (d1732 v h) (neg2 b78) (neg2 b30)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b70 : ¬ v 70 := u4x2 h.g5.c934 b29 b33 b62
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d3623 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 6 ∨ ¬ v 89 ∨ ¬ v 49 ∨ v 66 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b43 : ¬ v 43 := u4x0 (d3267 v h) (neg2 b49) b6 (neg2 b48)
  have b33 : ¬ v 33 := u3x0 (d3618 v h) b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b72 : v 72 := u8x0 (d3622 v h) b35 b6 (neg2 b89) (neg2 b49) b66 b63 (neg2 b60)
  have b69 : ¬ v 69 := u2x0 (d3285 v h) (neg2 b72)
  have b31 : v 31 := u5x0 (d1998 v h) (neg2 b89) b35 b69 b63
  have b32 : v 32 := u5x0 (d3041 v h) b35 b69 b66 (neg2 b92)
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b47 : ¬ v 47 := u9x1 (d3620 v h) (neg2 b31) b35 b6 (neg2 b89) (neg2 b49) b66 b63 (neg2 b60)
  have b34 : ¬ v 34 := u6x3 (d2325 v h) b47 b62 (neg2 b92) (neg2 b32) b43
  exact u4x4 h.g5.c937 b29 b33 b34 b62

theorem d3624 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 89 ∨ ¬ v 49 ∨ v 66 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : ¬ v 33 := u3x0 (d3618 v h) b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b35 : v 35 := u7x0 (d3623 v h) b6 (neg2 b89) (neg2 b49) b66 b63 (neg2 b60)
  have b34 : ¬ v 34 := u4x0 h.g2.c504 (neg2 b35) (neg2 b48) (neg2 b49)
  have b30 : ¬ v 30 := u3x1 (d1782 v h) (neg2 b13) (neg2 b35)
  exact u4x4 h.g5.c964 b30 b33 b34 b61

theorem d3625 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 89 ∨ ¬ v 49 ∨ v 66 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u6x0 (d3624 v h) (neg2 b89) (neg2 b49) b66 b63 (neg2 b60)
  have b33 : ¬ v 33 := u3x0 (d3618 v h) b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b8 : ¬ v 8 := u12x11 (d3163 v h) (neg2 b43) (neg2 b49) (neg2 b6) (neg2 b13) b7 b66 b62 (neg2 b89) b33 (neg2 b92) b63
  exact u4x4 (d3247 v h) (neg2 b43) (neg2 b49) b8 (neg2 b48)

theorem d3626 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 72 ∨ ¬ v 47 ∨ v 35 ∨ ¬ v 89 ∨ ¬ v 49 ∨ v 66 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : v 6 := u6x0 (d3624 v h) (neg2 b89) (neg2 b49) b66 b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b69 : v 69 := u5x3 (d1998 v h) b31 (neg2 b89) b35 b63
  have b19 : v 19 := u6x1 (d3037 v h) b35 b31 (neg2 b89) (neg2 b65) b63
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b12 : ¬ v 12 := u7x1 (d3358 v h) (neg2 b34) (neg2 b89) (neg2 b49) (neg2 b6) b63 (neg2 b48)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b79 : ¬ v 79 := u7x0 (d2159 v h) b62 (neg2 b49) (neg2 b18) (neg2 b19) (neg2 b47) (neg2 b29)
  have b52 : v 52 := u7x0 (d2096 v h) (neg2 b49) b63 (neg2 b47) b62 (neg2 b89) b50
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b53 : v 53 := u3x2 h.g8.c1444 (neg2 b92) (neg2 b80)
  have b8 : ¬ v 8 := u4x1 h.g1.c264 (neg2 b6) (neg2 b52) (neg2 b53)
  have b54 : ¬ v 54 := u4x3 h.g1.c373 (neg2 b18) (neg2 b19) (neg2 b53)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b55 : v 55 := u4x2 h.g6.c1261 b50 b54 b62
  have b39 : v 39 := u8x0 (d3026 v h) b72 (neg2 b14) (neg2 b49) b66 (neg2 b47) (neg2 b92) b62
  have b41 : ¬ v 41 := u4x1 h.g3.c563 (neg2 b39) (neg2 b53) (neg2 b55)
  have b40 : ¬ v 40 := u4x3 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39)
  have b36 : v 36 := u4x0 h.g5.c1045 b40 b41 b62
  have b37 : v 37 := u4x0 h.g5.c1072 b40 b41 b61
  exact u4x4 h.g2.c463 (neg2 b29) (neg2 b30) (neg2 b36) (neg2 b37)

theorem d3627 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 47 ∨ v 35 ∨ ¬ v 89 ∨ ¬ v 49 ∨ v 66 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : v 6 := u6x0 (d3624 v h) (neg2 b89) (neg2 b49) b66 b63 (neg2 b60)
  have b33 : ¬ v 33 := u3x0 (d3618 v h) b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b34 : v 34 := u4x2 h.g5.c937 b29 b33 b62
  have b32 : v 32 := u5x0 (d3041 v h) b35 b69 b66 (neg2 b92)
  have b12 : ¬ v 12 := u7x1 (d3358 v h) (neg2 b34) (neg2 b89) (neg2 b49) (neg2 b6) b63 (neg2 b48)
  have b8 : ¬ v 8 := u6x5 (d3159 v h) (neg2 b32) (neg2 b6) b62 (neg2 b89) b33
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  exact u12x12 (d3588 v h) (neg2 b14) b61 (neg2 b13) b66 (neg2 b89) b62 (neg2 b92) (neg2 b32) (neg2 b49) (neg2 b47) (neg2 b31) b63

theorem d3628 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ v 35 ∨ ¬ v 60 ∨ ¬ v 89 ∨ ¬ v 49 ∨ v 66 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b31 : ¬ v 31 := u8x0 (d3627 v h) (neg2 b47) b35 (neg2 b89) (neg2 b49) b66 b63 (neg2 b60)
  have b69 : v 69 := u5x3 (d1998 v h) b31 (neg2 b89) b35 b63
  have b72 : v 72 := u9x1 (d3626 v h) b31 (neg2 b47) b35 (neg2 b89) (neg2 b49) b66 b63 (neg2 b60)
  exact u2x2 (d3285 v h) (neg2 b69) (neg2 b72)

theorem d3629 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 43 ∨ ¬ v 6 ∨ ¬ v 89 ∨ ¬ v 49 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b77 : v 77 := u4x2 (d1645 v h) b43 b47 b62
  have b59 : v 59 := u4x2 h.g6.c1175 b44 b47 (neg2 b77)
  exact u6x6 (d3584 v h) (neg2 b77) (neg2 b6) (neg2 b89) (neg2 b49) (neg2 b59) (neg2 b92)

theorem d3630 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 49 ∨ v 66 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : ¬ v 33 := u3x0 (d3618 v h) b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b6 : v 6 := u6x0 (d3624 v h) (neg2 b89) (neg2 b49) b66 b63 (neg2 b60)
  have b43 : ¬ v 43 := u6x0 (d3625 v h) (neg2 b89) (neg2 b49) b66 b63 (neg2 b60)
  have b47 : v 47 := u6x0 (d3629 v h) b43 (neg2 b6) (neg2 b89) (neg2 b49) (neg2 b60)
  have b35 : v 35 := u7x1 (d3628 v h) (neg2 b47) (neg2 b60) (neg2 b89) (neg2 b49) b66 b63
  have b34 : ¬ v 34 := u4x0 h.g2.c504 (neg2 b35) (neg2 b48) (neg2 b49)
  have b30 : ¬ v 30 := u3x1 (d1782 v h) (neg2 b13) (neg2 b35)
  have b71 : ¬ v 71 := u4x3 h.g5.c965 b30 b33 b34
  have b29 : v 29 := u4x0 h.g5.c937 b33 b34 b62
  have b61 : v 61 := u4x2 (d2979 v h) b30 b71 b33
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b8 : v 8 := u3x2 h.g8.c1439 (neg2 b92) (neg2 b61)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b52 : v 52 := u7x0 (d2096 v h) (neg2 b49) b63 (neg2 b47) b62 (neg2 b89) b50
  have b54 : v 54 := u8x1 (d3115 v h) b50 (neg2 b6) (neg2 b89) b7 b62 (neg2 b92) (neg2 b8)
  have b53 : ¬ v 53 := u4x3 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b52)
  have b56 : ¬ v 56 := u4x3 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b54)
  exact u5x5 (d2415 v h) b53 b56 b78 b66 (neg2 b92)

theorem d3631 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 6 ∨ ¬ v 49 ∨ v 66 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b89 : ¬ v 89 := u5x0 (d3630 v h) (neg2 b49) b66 b63 (neg2 b60)
  have b59 : ¬ v 59 := u6x3 (d3587 v h) b89 b66 (neg2 b49) b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b5 : v 5 := u3x0 (d3526 v h) b89 (neg2 b60)
  have b45 : ¬ v 45 := u4x2 h.g0.c120 (neg2 b5) (neg2 b13) (neg2 b49)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b47 : v 47 := u4x1 h.g6.c1175 b44 b59 (neg2 b77)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b46 : v 46 := u3x2 h.g8.c1443 (neg2 b92) (neg2 b77)
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b33 : ¬ v 33 := u3x0 (d3618 v h) b63 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b30 : v 30 := u4x0 h.g5.c960 b33 b59 b35
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b69 : v 69 := u7x4 (d3409 v h) b31 (neg2 b46) (neg2 b88) (neg2 b92) b63 (neg2 b48)
  have b32 : ¬ v 32 := u4x0 h.g2.c500 (neg2 b34) (neg2 b46) (neg2 b48)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b12 : ¬ v 12 := u5x2 (d3082 v h) b35 b32 b66 (neg2 b92)
  have b65 : v 65 := u3x1 (d1861 v h) b12 b6
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b19 : v 19 := u5x1 (d2216 v h) (neg2 b65) (neg2 b64) (neg2 b30) (neg2 b29)
  exact u4x4 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b46) (neg2 b47)

theorem d3632 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 88 ∨ ¬ v 5 ∨ ¬ v 49 ∨ v 66 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b45 : ¬ v 45 := u4x2 h.g0.c120 (neg2 b5) (neg2 b13) (neg2 b49)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b46 : v 46 := u3x2 h.g8.c1443 (neg2 b92) (neg2 b77)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b34 : ¬ v 34 := u4x0 h.g2.c504 (neg2 b35) (neg2 b48) (neg2 b49)
  have b32 : ¬ v 32 := u4x0 h.g2.c501 (neg2 b35) (neg2 b46) (neg2 b49)
  exact u6x6 (d3548 v h) b32 b34 b66 (neg2 b88) (neg2 b5) (neg2 b60)

theorem d3633 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 66 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b33 : ¬ v 33 := u3x0 (d3618 v h) b63 (neg2 b60)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b89 : ¬ v 89 := u5x0 (d3630 v h) (neg2 b49) b66 b63 (neg2 b60)
  have b5 : v 5 := u3x0 (d3526 v h) b89 (neg2 b60)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u6x3 (d3587 v h) b89 b66 (neg2 b49) b63 (neg2 b60)
  have b45 : ¬ v 45 := u4x2 h.g0.c120 (neg2 b5) (neg2 b13) (neg2 b49)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b46 : v 46 := u3x2 h.g8.c1443 (neg2 b92) (neg2 b77)
  have b35 : ¬ v 35 := u6x0 (d3632 v h) (neg2 b88) (neg2 b5) (neg2 b49) b66 (neg2 b60)
  have b30 : v 30 := u4x0 h.g5.c960 b33 b59 b35
  have b6 : v 6 := u6x1 (d3631 v h) b35 (neg2 b49) b66 b63 (neg2 b60)
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b69 : v 69 := u7x4 (d3409 v h) b31 (neg2 b46) (neg2 b88) (neg2 b92) b63 (neg2 b48)
  have b32 : ¬ v 32 := u4x0 h.g2.c500 (neg2 b34) (neg2 b46) (neg2 b48)
  have b72 : ¬ v 72 := u2x1 (d3285 v h) (neg2 b69)
  have b12 : ¬ v 12 := u5x2 (d3082 v h) b35 b32 b66 (neg2 b92)
  have b8 : ¬ v 8 := u9x2 (d3586 v h) b72 (neg2 b46) (neg2 b6) (neg2 b88) (neg2 b5) b66 b63 (neg2 b60)
  exact u3x3 (d1872 v h) b14 b12 b8

theorem d3634 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 14 ∨ ¬ v 32 ∨ ¬ v 31 ∨ ¬ v 43 ∨ ¬ v 75 ∨ v 72 ∨ v 61 ∨ ¬ v 89 ∨ v 66 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b68 : v 68 := u3x1 (d1849 v h) (neg2 b60) b7
  have b49 : ¬ v 49 := u4x0 (d3633 v h) b66 b63 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b33 : ¬ v 33 := u3x0 (d3618 v h) b63 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b34 : v 34 := u4x2 h.g5.c937 b29 b33 b62
  have b46 : ¬ v 46 := u4x2 h.g2.c500 (neg2 b32) (neg2 b34) (neg2 b48)
  have b67 : v 67 := u4x2 h.g6.c1212 b46 b66 b49
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b42 : v 42 := u5x1 (d2396 v h) b39 b66 b72 (neg2 b92)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b40 : v 40 := u5x0 (d2508 v h) (neg2 b73) b61 b62 (neg2 b75)
  have b52 : v 52 := u8x0 (d3001 v h) (neg2 b40) (neg2 b42) (neg2 b14) b78 (neg2 b89) b63 b62
  have b54 : ¬ v 54 := u8x0 (d3148 v h) (neg2 b40) (neg2 b42) b78 (neg2 b26) (neg2 b24) (neg2 b89) b63
  have b55 : ¬ v 55 := u4x3 h.g2.c518 (neg2 b31) (neg2 b34) (neg2 b52)
  have b50 : v 50 := u6x0 (d2368 v h) b7 (neg2 b92) b54 (neg2 b34) (neg2 b32)
  have b51 : v 51 := u4x0 h.g7.c1288 b54 b55 b61
  exact u4x4 h.g3.c568 (neg2 b43) (neg2 b44) (neg2 b50) (neg2 b51)

theorem d3636 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 56 ∨ ¬ v 54 ∨ ¬ v 14 ∨ v 72 ∨ v 66 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b42 : v 42 := u5x1 (d2396 v h) b39 b66 b72 (neg2 b92)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b36 : ¬ v 36 := u3x0 (d1824 v h) (neg2 b42) (neg2 b14)
  have b40 : ¬ v 40 := u4x0 h.g3.c566 (neg2 b42) (neg2 b54) (neg2 b56)
  exact u4x4 h.g5.c1042 b36 b40 (neg2 b73) b62

theorem d3637 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 45 ∨ v 72 ∨ v 35 ∨ v 6 ∨ ¬ v 89 ∨ v 66 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b33 : ¬ v 33 := u3x0 (d3618 v h) b63 (neg2 b60)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b49 : ¬ v 49 := u4x0 (d3633 v h) b66 b63 (neg2 b60)
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b71 : ¬ v 71 := u5x0 (d1598 v h) (neg2 b45) (neg2 b89) (neg2 b46) (neg2 b92)
  have b30 : v 30 := u4x0 (d2979 v h) b71 b61 b33
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b69 : v 69 := u5x3 (d1998 v h) b31 (neg2 b89) b35 b63
  have b19 : v 19 := u6x1 (d3037 v h) b35 b31 (neg2 b89) (neg2 b65) b63
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b12 : ¬ v 12 := u3x1 (d1817 v h) (neg2 b34) (neg2 b29)
  have b14 : v 14 := u4x3 h.g4.c705 b6 b63 b12
  have b54 : v 54 := u7x0 (d3579 v h) (neg2 b69) (neg2 b45) (neg2 b14) (neg2 b89) b63 (neg2 b60)
  have b53 : ¬ v 53 := u4x2 h.g1.c373 (neg2 b18) (neg2 b19) (neg2 b54)
  have b56 : v 56 := u5x1 (d2415 v h) b53 b78 b66 (neg2 b92)
  have b39 : v 39 := u7x0 (d3636 v h) (neg2 b56) (neg2 b54) (neg2 b14) b72 b66 (neg2 b60)
  have b38 : ¬ v 38 := u4x0 h.g3.c537 (neg2 b39) (neg2 b45) (neg2 b46)
  have b41 : ¬ v 41 := u4x1 h.g3.c542 (neg2 b39) (neg2 b46) (neg2 b48)
  have b40 : ¬ v 40 := u4x3 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39)
  have b42 : v 42 := u4x3 h.g5.c1083 b38 b63 b41
  have b37 : v 37 := u4x0 h.g5.c1072 b40 b41 b61
  exact u3x3 (d1788 v h) (neg2 b37) (neg2 b42) (neg2 b13)

theorem d3639 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 35 ∨ ¬ v 89 ∨ v 49 ∨ v 66 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : ¬ v 75 := u2x1 (d2504 v h) (neg2 b72)
  have b69 : ¬ v 69 := u2x0 (d3285 v h) (neg2 b72)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  have b31 : v 31 := u5x0 (d1998 v h) (neg2 b89) b35 b69 b63
  have b32 : v 32 := u5x0 (d3041 v h) b35 b69 b66 (neg2 b92)
  exact u4x4 h.g2.c495 (neg2 b31) (neg2 b32) (neg2 b45) (neg2 b46)

theorem d3640 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 35 ∨ v 6 ∨ ¬ v 89 ∨ v 66 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b49 : ¬ v 49 := u4x0 (d3633 v h) b66 b63 (neg2 b60)
  have b72 : ¬ v 72 := u7x0 (d3639 v h) b35 (neg2 b89) b49 b66 b63 (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b64 : v 64 := u4x2 h.g6.c1185 b45 b63 b49
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b31 : v 31 := u5x0 (d1998 v h) (neg2 b89) b35 b69 b63
  have b32 : v 32 := u5x0 (d3041 v h) b35 b69 b66 (neg2 b92)
  have b14 : v 14 := u4x3 h.g4.c705 b6 b63 b12
  have b39 : v 39 := u12x0 (d3634 v h) (neg2 b14) (neg2 b32) (neg2 b31) (neg2 b43) (neg2 b75) b72 b61 (neg2 b89) b66 b63 (neg2 b60)
  have b40 : ¬ v 40 := u4x3 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39)
  have b38 : ¬ v 38 := u4x2 h.g2.c474 (neg2 b31) (neg2 b32) (neg2 b39)
  have b73 : ¬ v 73 := u5x1 (d2508 v h) b40 b61 b62 (neg2 b75)
  have b74 : ¬ v 74 := u3x1 h.g7.c1417 (neg2 b89) b38
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d3641 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 6 ∨ ¬ v 89 ∨ v 66 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : ¬ v 49 := u4x0 (d3633 v h) b66 b63 (neg2 b60)
  have b33 : ¬ v 33 := u3x0 (d3618 v h) b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b72 : ¬ v 72 := u7x0 (d3639 v h) b35 (neg2 b89) b49 b66 b63 (neg2 b92)
  have b45 : v 45 := u7x0 (d3640 v h) b35 b6 (neg2 b89) b66 b63 (neg2 b60)
  have b31 : v 31 := u9x0 (d3637 v h) (neg2 b45) b72 b35 b6 (neg2 b89) b66 b63 (neg2 b60)
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b34 : ¬ v 34 := u4x1 h.g2.c497 (neg2 b31) (neg2 b45) (neg2 b48)
  exact u4x4 h.g5.c937 b29 b33 b34 b62

theorem d3642 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 89 ∨ v 66 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : ¬ v 49 := u4x0 (d3633 v h) b66 b63 (neg2 b60)
  have b33 : ¬ v 33 := u3x0 (d3618 v h) b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b35 : v 35 := u6x0 (d3641 v h) b6 (neg2 b89) b66 b63 (neg2 b60)
  have b30 : ¬ v 30 := u3x1 (d1782 v h) (neg2 b13) (neg2 b35)
  have b71 : v 71 := u4x1 (d2979 v h) b30 b61 b33
  have b34 : v 34 := u4x2 h.g5.c964 b30 b33 b61
  have b31 : v 31 := u5x0 (d3140 v h) b30 b6 b61 b33
  have b59 : v 59 := u4x2 h.g5.c958 b30 b33 b61
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b45 : ¬ v 45 := u4x2 h.g2.c497 (neg2 b31) (neg2 b34) (neg2 b48)
  have b14 : v 14 := u4x3 h.g3.c702 b6 b63 (neg2 b59)
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b39 : v 39 := u12x0 (d3634 v h) (neg2 b14) (neg2 b32) (neg2 b31) (neg2 b43) (neg2 b75) b72 b61 (neg2 b89) b66 b63 (neg2 b60)
  have b42 : ¬ v 42 := u4x3 h.g2.c480 (neg2 b32) (neg2 b35) (neg2 b39)
  have b38 : ¬ v 38 := u4x2 h.g2.c474 (neg2 b31) (neg2 b32) (neg2 b39)
  have b41 : ¬ v 41 := u4x3 h.g2.c479 (neg2 b32) (neg2 b34) (neg2 b39)
  exact u4x4 h.g5.c1083 b38 b63 b41 b42

theorem d3643 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 35 ∨ ¬ v 89 ∨ v 66 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b49 : ¬ v 49 := u4x0 (d3633 v h) b66 b63 (neg2 b60)
  have b72 : ¬ v 72 := u7x0 (d3639 v h) b35 (neg2 b89) b49 b66 b63 (neg2 b92)
  have b6 : v 6 := u5x0 (d3642 v h) (neg2 b89) b66 b63 (neg2 b60)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b33 : ¬ v 33 := u3x0 (d3618 v h) b63 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b64 : v 64 := u4x2 h.g6.c1185 b45 b63 b49
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b31 : v 31 := u5x0 (d1998 v h) (neg2 b89) b35 b69 b63
  have b32 : v 32 := u5x0 (d3041 v h) b35 b69 b66 (neg2 b92)
  have b8 : ¬ v 8 := u6x5 (d3159 v h) (neg2 b32) (neg2 b6) b62 (neg2 b89) b33
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b39 : v 39 := u12x0 (d3634 v h) (neg2 b14) (neg2 b32) (neg2 b31) (neg2 b43) (neg2 b75) b72 b61 (neg2 b89) b66 b63 (neg2 b60)
  have b40 : ¬ v 40 := u4x3 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39)
  have b38 : ¬ v 38 := u4x2 h.g2.c474 (neg2 b31) (neg2 b32) (neg2 b39)
  have b73 : ¬ v 73 := u5x1 (d2508 v h) b40 b61 b62 (neg2 b75)
  have b74 : ¬ v 74 := u3x1 h.g7.c1417 (neg2 b89) b38
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d3644 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 35 ∨ ¬ v 89 ∨ v 66 ∨ v 63 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : ¬ v 33 := u3x0 (d3618 v h) b63 (neg2 b60)
  have b7 : ¬ v 7 := u2x0 (d3534 v h) (neg2 b60)
  have b92 : v 92 := u3x1 (d3189 v h) b7 (neg2 b60)
  have b6 : v 6 := u5x0 (d3642 v h) (neg2 b89) b66 b63 (neg2 b60)
  have b49 : ¬ v 49 := u4x0 (d3633 v h) b66 b63 (neg2 b60)
  have b45 : v 45 := u6x0 (d3643 v h) b35 (neg2 b89) b66 b63 (neg2 b60)
  have b8 : ¬ v 8 := u6x5 (d2450 v h) (neg2 b6) b49 (neg2 b45) (neg2 b92) b66
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b71 : ¬ v 71 := u5x0 (d1598 v h) (neg2 b45) (neg2 b89) (neg2 b46) (neg2 b92)
  have b30 : v 30 := u4x0 (d2979 v h) b71 b61 b33
  have b48 : v 48 := u2x0 (d3232 v h) (neg2 b60)
  have b12 : ¬ v 12 := u4x1 h.g1.c245 (neg2 b6) (neg2 b45) (neg2 b48)
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b72 : ¬ v 72 := u7x0 (d3639 v h) b35 (neg2 b89) b49 b66 b63 (neg2 b92)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b69 : v 69 := u5x3 (d1998 v h) b31 (neg2 b89) b35 b63
  have b19 : v 19 := u6x1 (d3037 v h) b35 b31 (neg2 b89) (neg2 b65) b63
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b54 : v 54 := u7x0 (d3579 v h) (neg2 b69) (neg2 b45) (neg2 b14) (neg2 b89) b63 (neg2 b60)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b53 : ¬ v 53 := u4x2 h.g1.c373 (neg2 b18) (neg2 b19) (neg2 b54)
  have b56 : v 56 := u5x1 (d2415 v h) b53 b78 b66 (neg2 b92)
  have b39 : v 39 := u7x0 (d3636 v h) (neg2 b56) (neg2 b54) (neg2 b14) b72 b66 (neg2 b60)
  have b38 : ¬ v 38 := u4x0 h.g3.c537 (neg2 b39) (neg2 b45) (neg2 b46)
  have b41 : ¬ v 41 := u4x1 h.g3.c542 (neg2 b39) (neg2 b46) (neg2 b48)
  have b40 : ¬ v 40 := u4x3 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39)
  have b36 : v 36 := u4x0 h.g5.c1045 b40 b41 b62
  have b42 : v 42 := u4x3 h.g5.c1083 b38 b63 b41
  exact u3x3 (d1824 v h) (neg2 b36) (neg2 b42) (neg2 b14)

end Cached8101.ThreeBackup
