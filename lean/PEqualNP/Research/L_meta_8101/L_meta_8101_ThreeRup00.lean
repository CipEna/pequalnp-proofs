import PEqualNP.Research.L_meta_8101.L_meta_8101_ThreeInput

namespace Cached8101.ThreeBackup

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d1451 (v : Nat → Prop) (h : Inputs v) : v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected z
  have b81 : v 81 := u1x0 h.g8.c1449 
  exact u2x2 h.g7.c1346 (neg2 b81) b58

theorem d1452 (v : Nat → Prop) (h : Inputs v) : v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected z
  have b84 : v 84 := u1x0 h.g8.c1450 
  exact u2x2 h.g7.c1371 (neg2 b84) b57

theorem d1453 (v : Nat → Prop) (h : Inputs v) : v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected z
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b58 : v 58 := u1x0 (d1451 v h) 
  exact u3x3 h.g7.c1372 (neg2 b84) (neg2 b58) b2

theorem d1454 (v : Nat → Prop) (h : Inputs v) : v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected z
  have b57 : v 57 := u1x0 (d1452 v h) 
  have b81 : v 81 := u1x0 h.g8.c1449 
  exact u3x3 h.g7.c1347 (neg2 b81) (neg2 b57) b3

theorem d1456 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 59 ∨ v 60 ∨ v 61 ∨ v 62 ∨ ¬ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b23 : v 23 := u3x2 h.g7.c1374 (neg2 b84) (neg2 b66)
  have b22 : v 22 := u3x2 h.g7.c1349 (neg2 b81) (neg2 b66)
  have b50 : v 50 := u4x0 h.g6.c1255 b54 b60 b62
  have b51 : v 51 := u4x0 h.g6.c1282 b54 b59 b61
  exact u4x4 h.g2.c442 (neg2 b22) (neg2 b23) (neg2 b50) (neg2 b51)

theorem d1462 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 59 ∨ v 60 ∨ v 50 ∨ v 51 ∨ v 5 ∨ v 6 ∨ ¬ v 8 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b58 : v 58 := u1x0 (d1451 v h) 
  have b57 : v 57 := u1x0 (d1452 v h) 
  have b62 : v 62 := u4x3 h.g6.c1255 b50 b54 b60
  have b61 : v 61 := u4x3 h.g6.c1282 b51 b54 b59
  have b11 : v 11 := u4x2 h.g3.c632 b5 (neg2 b58) (neg2 b62)
  have b12 : v 12 := u4x2 h.g4.c713 b6 (neg2 b57) (neg2 b61)
  exact u4x4 h.g0.c17 (neg2 b7) (neg2 b11) (neg2 b8) (neg2 b12)

theorem d1465 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 6 ∨ v 59 ∨ ¬ v 8 ∨ ¬ v 54 ∨ ¬ v 7 ∨ ¬ v 53 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b57 : v 57 := u1x0 (d1452 v h) 
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b65 : v 65 := u4x3 h.g4.c712 b6 (neg2 b57) b12
  have b14 : v 14 := u4x3 h.g4.c714 b6 (neg2 b57) b12
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b21 : ¬ v 21 := u4x3 h.g0.c165 (neg2 b8) (neg2 b14) (neg2 b18)
  have b16 : ¬ v 16 := u4x2 h.g0.c29 (neg2 b2) (neg2 b7) (neg2 b18)
  have b19 : ¬ v 19 := u4x1 h.g1.c373 (neg2 b18) (neg2 b53) (neg2 b54)
  exact u4x4 h.g4.c798 b16 b19 b59 b21

theorem d1473 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 59 ∨ v 61 ∨ ¬ v 54 ∨ ¬ v 7 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b47 : ¬ v 47 := u4x1 h.g3.c583 (neg2 b46) (neg2 b53) (neg2 b54)
  have b44 : ¬ v 44 := u4x2 h.g0.c113 (neg2 b2) (neg2 b7) (neg2 b46)
  exact u4x4 h.g6.c1174 b44 b47 b59 b61

theorem d1476 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 87 ∨ ¬ v 79 ∨ ¬ v 8 ∨ ¬ v 61 ∨ ¬ v 7 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b52 : ¬ v 52 := u4x2 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b53)
  have b89 : ¬ v 89 := u3x0 h.g7.c1414 (neg2 b61) b6
  have b88 : ¬ v 88 := u3x0 h.g7.c1411 (neg2 b79) b52
  exact u3x3 h.g7.c1395 b87 b88 b89

theorem d1477 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ ¬ v 8 ∨ v 59 ∨ v 54 ∨ v 60 ∨ ¬ v 7 ∨ v 51 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b50 : ¬ v 50 := u4x2 h.g1.c255 (neg2 b3) (neg2 b8) (neg2 b53)
  have b78 : ¬ v 78 := u3x1 h.g7.c1378 (neg2 b84) b51
  have b80 : ¬ v 80 := u4x3 h.g6.c1283 b51 b54 b59
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b62 : v 62 := u4x3 h.g6.c1258 b50 b54 (neg2 b79)
  have b61 : v 61 := u4x3 h.g6.c1282 b51 b54 b59
  have b5 : ¬ v 5 := u7x0 (d1476 v h) b87 (neg2 b79) (neg2 b8) (neg2 b61) (neg2 b7) (neg2 b53)
  have b6 : v 6 := u9x6 (d1462 v h) b54 b59 b60 b50 b51 b5 (neg2 b8) (neg2 b7)
  have b89 : ¬ v 89 := u3x0 h.g7.c1413 (neg2 b62) b5
  have b52 : ¬ v 52 := u4x2 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b53)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  exact u3x3 h.g7.c1411 (neg2 b88) (neg2 b79) b52

theorem d1478 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 59 ∨ ¬ v 53 ∨ v 54 ∨ v 60 ∨ ¬ v 7 ∨ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b57 : v 57 := u1x0 (d1452 v h) 
  have b58 : v 58 := u1x0 (d1451 v h) 
  have b87 : v 87 := u8x0 (d1477 v h) (neg2 b8) b59 b54 b60 (neg2 b7) b51 (neg2 b53)
  have b5 : v 5 := u3x2 h.g7.c1397 (neg2 b87) (neg2 b58)
  have b6 : v 6 := u3x2 h.g7.c1398 (neg2 b87) (neg2 b57)
  exact u4x4 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d1481 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 54 ∨ ¬ v 8 ∨ ¬ v 59 ∨ ¬ v 60 ∨ ¬ v 7 ∨ v 78 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b58 : v 58 := u1x0 (d1451 v h) 
  have b57 : v 57 := u1x0 (d1452 v h) 
  have b50 : ¬ v 50 := u4x2 h.g1.c255 (neg2 b3) (neg2 b8) (neg2 b53)
  have b87 : ¬ v 87 := u3x0 h.g7.c1397 (neg2 b58) b5
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b62 : ¬ v 62 := u4x3 h.g3.c629 b5 (neg2 b58) (neg2 b60)
  have b13 : v 13 := u4x3 h.g3.c630 b5 (neg2 b58) (neg2 b60)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b79 : ¬ v 79 := u4x2 h.g6.c1258 b50 b54 b62
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8)
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b6 : v 6 := u4x0 h.g4.c711 (neg2 b57) (neg2 b59) b14
  have b52 : v 52 := u3x2 h.g7.c1419 (neg2 b89) (neg2 b80)
  exact u4x4 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b52) (neg2 b53)

theorem d1482 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 8 ∨ ¬ v 59 ∨ ¬ v 60 ∨ ¬ v 7 ∨ v 51 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b57 : v 57 := u1x0 (d1452 v h) 
  have b78 : ¬ v 78 := u3x1 h.g7.c1378 (neg2 b84) b51
  have b5 : v 5 := u8x0 (d1481 v h) b54 (neg2 b8) (neg2 b59) (neg2 b60) (neg2 b7) b78 (neg2 b53)
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b52 : ¬ v 52 := u4x2 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b53)
  have b87 : ¬ v 87 := u3x0 h.g7.c1398 (neg2 b57) b6
  have b88 : ¬ v 88 := u3x0 h.g7.c1406 (neg2 b59) b6
  have b61 : ¬ v 61 := u4x3 h.g4.c710 b6 (neg2 b57) (neg2 b59)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b79 : ¬ v 79 := u4x2 h.g7.c1285 b51 b54 b61
  have b80 : ¬ v 80 := u3x1 h.g7.c1419 (neg2 b89) b52
  exact u3x3 h.g8.c1448 b78 b79 b80

theorem d1483 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 8 ∨ ¬ v 59 ∨ ¬ v 7 ∨ v 78 ∨ ¬ v 53 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b57 : v 57 := u1x0 (d1452 v h) 
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b52 : ¬ v 52 := u4x2 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b53)
  have b87 : ¬ v 87 := u3x0 h.g7.c1398 (neg2 b57) b6
  have b88 : ¬ v 88 := u3x0 h.g7.c1406 (neg2 b59) b6
  have b65 : v 65 := u4x3 h.g4.c709 b6 (neg2 b57) (neg2 b59)
  have b14 : v 14 := u4x3 h.g4.c711 b6 (neg2 b57) (neg2 b59)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b56 : ¬ v 56 := u4x3 h.g1.c270 (neg2 b8) (neg2 b14) (neg2 b53)
  have b80 : ¬ v 80 := u3x1 h.g7.c1419 (neg2 b89) b52
  have b16 : ¬ v 16 := u4x2 h.g0.c29 (neg2 b2) (neg2 b7) (neg2 b18)
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b63 : ¬ v 63 := u3x1 h.g7.c1373 (neg2 b84) b16
  exact u4x4 h.g7.c1296 b52 b63 (neg2 b79) b56

theorem d1487 (v : Nat → Prop) (h : Inputs v) : v 65 ∨ v 63 ∨ v 6 ∨ ¬ v 8 ∨ v 52 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : ¬ v 65 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b57 : v 57 := u1x0 (d1452 v h) 
  have b12 : v 12 := u4x2 h.g4.c712 b6 (neg2 b57) b65
  have b55 : v 55 := u4x2 h.g7.c1297 b52 b63 b65
  exact u4x4 h.g1.c269 (neg2 b8) (neg2 b12) (neg2 b53) (neg2 b55)

theorem d1495 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 8 ∨ v 60 ∨ v 62 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b50 : ¬ v 50 := u4x2 h.g1.c255 (neg2 b3) (neg2 b8) (neg2 b53)
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  have b15 : ¬ v 15 := u4x2 h.g0.c150 (neg2 b3) (neg2 b8) (neg2 b18)
  have b19 : ¬ v 19 := u4x1 h.g1.c373 (neg2 b18) (neg2 b53) (neg2 b54)
  exact u4x4 h.g4.c769 b15 b19 b60 b62

theorem d1496 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 8 ∨ v 60 ∨ v 62 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b50 : ¬ v 50 := u4x2 h.g1.c255 (neg2 b3) (neg2 b8) (neg2 b53)
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  have b47 : ¬ v 47 := u4x1 h.g3.c583 (neg2 b46) (neg2 b53) (neg2 b54)
  have b43 : ¬ v 43 := u4x2 h.g1.c234 (neg2 b3) (neg2 b8) (neg2 b46)
  exact u4x4 h.g6.c1147 b43 b47 b60 b62

theorem d1506 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 8 ∨ ¬ v 76 ∨ ¬ v 7 ∨ v 60 ∨ ¬ v 46 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b58 : v 58 := u1x0 (d1451 v h) 
  have b57 : v 57 := u1x0 (d1452 v h) 
  have b15 : ¬ v 15 := u4x2 h.g0.c150 (neg2 b3) (neg2 b8) (neg2 b18)
  have b16 : ¬ v 16 := u4x2 h.g0.c29 (neg2 b2) (neg2 b7) (neg2 b18)
  have b63 : ¬ v 63 := u3x1 h.g7.c1373 (neg2 b84) b16
  have b65 : ¬ v 65 := u4x3 h.g4.c770 b15 b19 b60
  have b21 : v 21 := u4x3 h.g4.c771 b15 b19 b60
  have b45 : v 45 := u4x0 h.g6.c1186 b63 (neg2 b76) b65
  have b13 : ¬ v 13 := u4x1 h.g0.c39 (neg2 b7) (neg2 b18) (neg2 b21)
  have b14 : ¬ v 14 := u4x1 h.g0.c165 (neg2 b8) (neg2 b18) (neg2 b21)
  have b5 : ¬ v 5 := u4x0 h.g0.c117 (neg2 b7) (neg2 b45) (neg2 b46)
  have b6 : ¬ v 6 := u4x0 h.g1.c243 (neg2 b8) (neg2 b45) (neg2 b46)
  have b11 : v 11 := u4x2 h.g3.c633 b5 (neg2 b58) b13
  have b12 : v 12 := u4x2 h.g4.c714 b6 (neg2 b57) b14
  exact u4x4 h.g0.c17 (neg2 b7) (neg2 b11) (neg2 b8) (neg2 b12)

theorem d1508 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 61 ∨ ¬ v 8 ∨ ¬ v 76 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 62 ∨ ¬ v 46 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : v 58 := u1x0 (d1451 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u3x0 h.g7.c1413 (neg2 b62) b5
  have b11 : v 11 := u4x2 h.g3.c632 b5 (neg2 b58) (neg2 b62)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b12 : ¬ v 12 := u4x3 h.g0.c17 (neg2 b7) (neg2 b11) (neg2 b8)
  have b45 : v 45 := u3x2 h.g7.c1410 (neg2 b88) (neg2 b76)
  have b6 : v 6 := u4x0 h.g3.c704 b63 b12 (neg2 b61)
  exact u4x4 h.g1.c243 (neg2 b6) (neg2 b8) (neg2 b45) (neg2 b46)

theorem d1509 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 76 ∨ ¬ v 7 ∨ ¬ v 62 ∨ v 60 ∨ ¬ v 46 ∨ v 44 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b16 : ¬ v 16 := u4x2 h.g0.c29 (neg2 b2) (neg2 b7) (neg2 b18)
  have b63 : ¬ v 63 := u3x1 h.g7.c1373 (neg2 b84) b16
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b19 : v 19 := u7x0 (d1506 v h) (neg2 b8) (neg2 b76) (neg2 b7) b60 (neg2 b46) (neg2 b18)
  have b47 : ¬ v 47 := u4x3 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b46)
  have b61 : v 61 := u4x3 h.g6.c1177 b44 b47 (neg2 b76)
  have b5 : v 5 := u8x0 (d1508 v h) (neg2 b61) (neg2 b8) (neg2 b76) b63 (neg2 b7) (neg2 b62) (neg2 b46)
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b45 : ¬ v 45 := u4x2 h.g0.c117 (neg2 b5) (neg2 b7) (neg2 b46)
  have b89 : ¬ v 89 := u3x0 h.g7.c1414 (neg2 b61) b6
  have b88 : ¬ v 88 := u3x0 h.g7.c1410 (neg2 b76) b45
  exact u3x3 h.g7.c1395 b87 b88 b89

theorem d1512 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 65 ∨ ¬ v 8 ∨ ¬ v 7 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b57 : v 57 := u1x0 (d1452 v h) 
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b51 : v 51 := u3x2 h.g7.c1378 (neg2 b84) (neg2 b78)
  have b50 : v 50 := u3x2 h.g7.c1353 (neg2 b81) (neg2 b78)
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b52 : ¬ v 52 := u4x3 h.g0.c133 (neg2 b2) (neg2 b5) (neg2 b51)
  have b12 : v 12 := u4x2 h.g4.c712 b6 (neg2 b57) b65
  have b55 : v 55 := u4x2 h.g7.c1306 b52 (neg2 b78) b65
  exact u4x4 h.g1.c257 (neg2 b3) (neg2 b12) (neg2 b50) (neg2 b55)

theorem d1516 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 47 ∨ ¬ v 8 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 60 ∨ ¬ v 46 ∨ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b58 : v 58 := u1x0 (d1451 v h) 
  have b43 : ¬ v 43 := u4x2 h.g1.c234 (neg2 b3) (neg2 b8) (neg2 b46)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u3x0 h.g7.c1405 (neg2 b60) b5
  have b62 : ¬ v 62 := u4x3 h.g3.c629 b5 (neg2 b58) (neg2 b60)
  have b13 : v 13 := u4x3 h.g3.c630 b5 (neg2 b58) (neg2 b60)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b76 : ¬ v 76 := u4x2 h.g6.c1150 b43 b47 b62
  have b48 : v 48 := u4x2 h.g6.c1153 b43 b47 b62
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8)
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b12 : ¬ v 12 := u4x1 h.g1.c248 (neg2 b8) (neg2 b46) (neg2 b48)
  have b45 : v 45 := u3x2 h.g7.c1418 (neg2 b89) (neg2 b77)
  have b6 : v 6 := u4x0 h.g4.c705 b63 b12 b14
  exact u4x4 h.g1.c243 (neg2 b6) (neg2 b8) (neg2 b45) (neg2 b46)

theorem d1517 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 45 ∨ v 6 ∨ v 47 ∨ v 87 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b75 : ¬ v 75 := u3x1 h.g7.c1377 (neg2 b84) b44
  have b77 : ¬ v 77 := u4x3 h.g6.c1175 b44 b47 b59
  have b61 : v 61 := u4x3 h.g6.c1174 b44 b47 b59
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b89 : ¬ v 89 := u3x0 h.g7.c1414 (neg2 b61) b6
  have b88 : ¬ v 88 := u3x0 h.g7.c1410 (neg2 b76) b45
  exact u3x3 h.g7.c1395 b87 b88 b89

theorem d1523 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ v 63 ∨ ¬ v 55 ∨ v 65 ∨ ¬ v 5 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b45 : ¬ v 45 := u4x3 h.g0.c112 (neg2 b2) (neg2 b5) (neg2 b44)
  have b48 : ¬ v 48 := u4x1 h.g3.c577 (neg2 b44) (neg2 b51) (neg2 b55)
  exact u4x4 h.g6.c1189 b45 b63 b48 b65

theorem d1530 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 6 ∨ v 45 ∨ v 16 ∨ ¬ v 46 ∨ v 44 ∨ ¬ v 65 ∨ v 87 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b19 : v 19 := u4x1 h.g4.c797 b16 b59 (neg2 b65)
  have b47 : v 47 := u6x3 (d1517 v h) b59 b45 b6 b87 b44
  exact u4x4 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b46) (neg2 b47)

theorem d1537 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 6 ∨ ¬ v 11 ∨ v 65 ∨ v 63 ∨ ¬ v 8 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b53 : ¬ v 53 := u4x3 h.g1.c255 (neg2 b3) (neg2 b8) (neg2 b50)
  have b52 : ¬ v 52 := u4x3 h.g1.c254 (neg2 b3) (neg2 b6) (neg2 b50)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b79 : ¬ v 79 := u4x2 h.g7.c1294 b52 b63 b65
  have b55 : v 55 := u4x2 h.g7.c1297 b52 b63 b65
  have b78 : v 78 := u3x0 h.g8.c1448 b79 b80
  have b51 : ¬ v 51 := u4x2 h.g0.c136 (neg2 b2) (neg2 b11) (neg2 b55)
  exact u3x3 h.g7.c1378 (neg2 b84) (neg2 b78) b51

theorem d1538 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 78 ∨ ¬ v 11 ∨ v 65 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b79 : ¬ v 79 := u4x2 h.g7.c1294 b52 b63 b65
  have b55 : v 55 := u4x2 h.g7.c1297 b52 b63 b65
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b53 : ¬ v 53 := u4x2 h.g0.c143 (neg2 b7) (neg2 b11) (neg2 b55)
  exact u3x3 h.g8.c1444 (neg2 b92) (neg2 b80) b53

theorem d1539 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 11 ∨ v 65 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b57 : v 57 := u1x0 (d1452 v h) 
  have b12 : ¬ v 12 := u4x3 h.g0.c17 (neg2 b7) (neg2 b11) (neg2 b8)
  have b6 : v 6 := u4x0 h.g4.c712 (neg2 b57) b12 b65
  have b48 : ¬ v 48 := u4x3 h.g0.c122 (neg2 b7) (neg2 b11) (neg2 b46)
  have b45 : ¬ v 45 := u4x2 h.g1.c243 (neg2 b6) (neg2 b8) (neg2 b46)
  exact u4x4 h.g6.c1189 b45 b63 b48 b65

theorem d1540 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 6 ∨ ¬ v 11 ∨ v 65 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b22 : v 22 := u3x2 h.g7.c1349 (neg2 b81) (neg2 b66)
  have b23 : v 23 := u3x2 h.g7.c1374 (neg2 b84) (neg2 b66)
  have b24 : ¬ v 24 := u4x3 h.g0.c170 (neg2 b3) (neg2 b6) (neg2 b22)
  have b27 : ¬ v 27 := u4x3 h.g0.c52 (neg2 b2) (neg2 b11) (neg2 b23)
  exact u4x4 h.g4.c892 b24 b63 b27 b65

theorem d1541 (v : Nat → Prop) (h : Inputs v) : v 65 ∨ v 63 ∨ v 5 ∨ ¬ v 7 ∨ ¬ v 8 ∨ v 75 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : ¬ v 65 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u1x0 (d1451 v h) 
  have b57 : v 57 := u1x0 (d1452 v h) 
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b87 : ¬ v 87 := u3x0 h.g7.c1397 (neg2 b58) b5
  have b89 : ¬ v 89 := u2x0 h.g7.c1412 b65
  have b11 : v 11 := u4x2 h.g3.c631 b5 (neg2 b58) b65
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b12 : ¬ v 12 := u4x3 h.g0.c17 (neg2 b7) (neg2 b11) (neg2 b8)
  have b6 : v 6 := u4x0 h.g4.c712 (neg2 b57) b12 b65
  have b50 : ¬ v 50 := u7x0 (d1537 v h) (neg2 b6) (neg2 b11) b65 b63 (neg2 b8) (neg2 b92)
  have b78 : ¬ v 78 := u3x1 h.g7.c1353 (neg2 b81) b50
  have b52 : v 52 := u7x0 (d1538 v h) b78 (neg2 b11) b65 b63 (neg2 b7) (neg2 b92)
  have b53 : ¬ v 53 := u4x3 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b52)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b46 : ¬ v 46 := u6x0 (d1539 v h) (neg2 b11) b65 b63 (neg2 b7) (neg2 b8)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b45 : v 45 := u3x2 h.g7.c1410 (neg2 b88) (neg2 b76)
  have b66 : ¬ v 66 := u5x0 (d1540 v h) (neg2 b6) (neg2 b11) b65 b63
  have b56 : v 56 := u4x3 h.g7.c1323 b53 b66 (neg2 b79)
  have b49 : v 49 := u4x3 h.g6.c1215 b46 b66 (neg2 b76)
  exact u4x4 h.g3.c582 (neg2 b45) (neg2 b49) (neg2 b52) (neg2 b56)

theorem d1542 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ v 78 ∨ ¬ v 45 ∨ v 66 ∨ ¬ v 49 ∨ ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b53 : ¬ v 53 := u4x3 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b52)
  have b56 : ¬ v 56 := u4x3 h.g3.c582 (neg2 b45) (neg2 b49) (neg2 b52)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b79 : ¬ v 79 := u4x2 h.g7.c1323 b53 b66 b56
  exact u3x3 h.g8.c1448 b78 b79 b80

theorem d1543 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 52 ∨ v 50 ∨ v 43 ∨ ¬ v 49 ∨ v 63 ∨ v 5 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u1x0 (d1451 v h) 
  have b87 : ¬ v 87 := u3x0 h.g7.c1397 (neg2 b58) b5
  have b56 : v 56 := u4x3 h.g7.c1296 b52 b63 (neg2 b79)
  have b88 : ¬ v 88 := u3x0 h.g7.c1411 (neg2 b79) b52
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b47 : v 47 := u4x1 h.g6.c1147 b43 b60 b62
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  exact u4x4 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b54) (neg2 b56)

theorem d1544 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 45 ∨ v 66 ∨ ¬ v 49 ∨ ¬ v 6 ∨ ¬ v 11 ∨ v 63 ∨ v 5 ∨ ¬ v 7 ∨ ¬ v 8 ∨ v 60 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b43 : ¬ v 43 := u4x2 h.g1.c233 (neg2 b3) (neg2 b6) (neg2 b45)
  have b78 : ¬ v 78 := u3x1 h.g7.c1353 (neg2 b81) b50
  have b52 : ¬ v 52 := u8x0 (d1542 v h) b78 (neg2 b45) b66 (neg2 b49) (neg2 b6) (neg2 b8) (neg2 b92)
  have b79 : ¬ v 79 := u8x0 (d1543 v h) b52 b50 b43 (neg2 b49) b63 b5 b60
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b53 : v 53 := u3x2 h.g8.c1444 (neg2 b92) (neg2 b80)
  have b55 : v 55 := u4x2 h.g7.c1298 b52 b63 (neg2 b80)
  exact u4x4 h.g0.c143 (neg2 b7) (neg2 b11) (neg2 b53) (neg2 b55)

theorem d1545 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 45 ∨ ¬ v 6 ∨ v 5 ∨ v 60 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b43 : ¬ v 43 := u4x2 h.g1.c233 (neg2 b3) (neg2 b6) (neg2 b45)
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b47 : v 47 := u4x1 h.g6.c1147 b43 b60 b62
  have b22 : ¬ v 22 := u4x2 h.g0.c170 (neg2 b3) (neg2 b6) (neg2 b24)
  have b26 : ¬ v 26 := u4x1 h.g2.c433 (neg2 b24) (neg2 b45) (neg2 b47)
  exact u4x4 h.g4.c850 b22 b26 b60 b62

theorem d1546 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 11 ∨ ¬ v 19 ∨ ¬ v 18 ∨ ¬ v 7 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b39 : v 39 := u3x2 h.g8.c1442 (neg2 b92) (neg2 b74)
  have b37 : ¬ v 37 := u4x2 h.g0.c92 (neg2 b2) (neg2 b7) (neg2 b39)
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b7) (neg2 b11) (neg2 b39)
  have b40 : ¬ v 40 := u4x3 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39)
  exact u4x4 h.g5.c1073 b37 b40 b41 (neg2 b74)

theorem d1548 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 67 ∨ ¬ v 47 ∨ v 66 ∨ ¬ v 49 ∨ ¬ v 19 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b39 : ¬ v 39 := u4x2 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b40)
  have b42 : ¬ v 42 := u4x1 h.g3.c545 (neg2 b40) (neg2 b47) (neg2 b49)
  exact u4x4 h.g6.c1104 b39 b66 b67 b42

theorem d1551 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 47 ∨ ¬ v 45 ∨ ¬ v 6 ∨ v 60 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b22 : ¬ v 22 := u4x2 h.g0.c170 (neg2 b3) (neg2 b6) (neg2 b24)
  have b26 : ¬ v 26 := u4x1 h.g2.c433 (neg2 b24) (neg2 b45) (neg2 b47)
  exact u4x4 h.g4.c851 b22 b26 b60 (neg2 b68)

theorem d1552 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 40 ∨ v 67 ∨ v 66 ∨ ¬ v 8 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b39 : v 39 := u4x0 h.g6.c1104 b66 b67 b42
  have b36 : v 36 := u4x0 h.g5.c1041 b40 b60 b42
  exact u4x4 h.g0.c213 (neg2 b3) (neg2 b8) (neg2 b36) (neg2 b39)

theorem d1553 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 56 ∨ ¬ v 88 ∨ ¬ v 50 ∨ ¬ v 45 ∨ ¬ v 49 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b38 : ¬ v 38 := u4x0 h.g3.c540 (neg2 b42) (neg2 b45) (neg2 b49)
  have b36 : ¬ v 36 := u4x0 h.g3.c552 (neg2 b42) (neg2 b50) (neg2 b56)
  have b73 : ¬ v 73 := u3x1 h.g7.c1409 (neg2 b88) b38
  have b72 : ¬ v 72 := u3x1 h.g7.c1351 (neg2 b81) b36
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d1555 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 42 ∨ v 66 ∨ v 74 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b73 : ¬ v 73 := u4x2 h.g6.c1107 b39 b66 b42
  have b41 : v 41 := u4x2 h.g6.c1110 b39 b66 b42
  have b72 : v 72 := u3x0 h.g8.c1446 b73 b74
  have b37 : ¬ v 37 := u4x2 h.g0.c94 (neg2 b2) (neg2 b11) (neg2 b41)
  exact u3x3 h.g7.c1376 (neg2 b84) (neg2 b72) b37

theorem d1556 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 66 ∨ v 74 ∨ ¬ v 11 ∨ ¬ v 19 ∨ ¬ v 18 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b39 : v 39 := u5x0 (d1555 v h) b42 b66 b74 (neg2 b11)
  have b37 : ¬ v 37 := u4x2 h.g0.c92 (neg2 b2) (neg2 b7) (neg2 b39)
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b7) (neg2 b11) (neg2 b39)
  have b40 : ¬ v 40 := u4x3 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39)
  exact u4x4 h.g5.c1074 b37 b40 b41 b42

theorem d1557 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 42 ∨ v 66 ∨ ¬ v 49 ∨ ¬ v 6 ∨ v 74 ∨ ¬ v 11 ∨ v 63 ∨ v 5 ∨ ¬ v 7 ∨ ¬ v 8 ∨ v 60 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b58 : v 58 := u1x0 (d1451 v h) 
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b87 : ¬ v 87 := u3x0 h.g7.c1397 (neg2 b58) b5
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b50 : v 50 := u12x0 (d1544 v h) (neg2 b45) b66 (neg2 b49) (neg2 b6) (neg2 b11) b63 b5 (neg2 b7) (neg2 b8) b60 (neg2 b92)
  have b89 : ¬ v 89 := u6x0 (d1545 v h) (neg2 b45) (neg2 b6) b5 b60 (neg2 b68)
  have b53 : ¬ v 53 := u4x3 h.g1.c255 (neg2 b3) (neg2 b8) (neg2 b50)
  have b52 : ¬ v 52 := u4x3 h.g1.c254 (neg2 b3) (neg2 b6) (neg2 b50)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b79 : ¬ v 79 := u3x1 h.g7.c1411 (neg2 b88) b52
  have b56 : ¬ v 56 := u7x1 (d1553 v h) (neg2 b42) (neg2 b88) (neg2 b50) (neg2 b45) (neg2 b49) b74
  have b78 : v 78 := u3x0 h.g8.c1448 b79 b80
  have b55 : v 55 := u4x2 h.g7.c1335 b53 (neg2 b78) b56
  have b51 : v 51 := u3x2 h.g7.c1378 (neg2 b84) (neg2 b78)
  exact u4x4 h.g0.c136 (neg2 b2) (neg2 b11) (neg2 b51) (neg2 b55)

theorem d1558 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 36 ∨ v 80 ∨ v 53 ∨ ¬ v 42 ∨ v 66 ∨ ¬ v 6 ∨ ¬ v 11 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b52 : ¬ v 52 := u4x3 h.g1.c254 (neg2 b3) (neg2 b6) (neg2 b50)
  have b56 : ¬ v 56 := u4x3 h.g3.c552 (neg2 b36) (neg2 b42) (neg2 b50)
  have b79 : ¬ v 79 := u4x2 h.g7.c1296 b52 b63 b56
  have b55 : v 55 := u4x2 h.g7.c1326 b53 b66 b56
  have b78 : v 78 := u3x0 h.g8.c1448 b79 b80
  have b51 : ¬ v 51 := u4x2 h.g0.c136 (neg2 b2) (neg2 b11) (neg2 b55)
  exact u3x3 h.g7.c1378 (neg2 b84) (neg2 b78) b51

theorem d1559 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 26 ∨ v 80 ∨ v 53 ∨ ¬ v 24 ∨ v 62 ∨ ¬ v 42 ∨ v 66 ∨ ¬ v 49 ∨ ¬ v 6 ∨ ¬ v 11 ∨ v 63 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b43 : ¬ v 43 := u4x2 h.g3.c531 (neg2 b36) (neg2 b42) (neg2 b49)
  have b47 : v 47 := u4x1 h.g6.c1147 b43 b60 b62
  have b50 : ¬ v 50 := u9x0 (d1558 v h) (neg2 b36) b80 b53 (neg2 b42) b66 (neg2 b6) (neg2 b11) b63
  have b78 : ¬ v 78 := u3x1 h.g7.c1353 (neg2 b81) b50
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b52 : ¬ v 52 := u4x2 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b54)
  have b56 : ¬ v 56 := u4x3 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b54)
  exact u4x4 h.g7.c1296 b52 b63 (neg2 b79) b56

theorem d1560 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 40 ∨ ¬ v 26 ∨ v 80 ∨ ¬ v 24 ∨ v 62 ∨ ¬ v 42 ∨ v 63 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b78 : ¬ v 78 := u3x1 h.g7.c1353 (neg2 b81) b50
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b52 : ¬ v 52 := u4x2 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b54)
  have b56 : ¬ v 56 := u4x3 h.g3.c566 (neg2 b40) (neg2 b42) (neg2 b54)
  exact u4x4 h.g7.c1296 b52 b63 (neg2 b79) b56

theorem d1561 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 80 ∨ v 60 ∨ v 53 ∨ ¬ v 24 ∨ v 62 ∨ ¬ v 42 ∨ v 66 ∨ ¬ v 49 ∨ ¬ v 6 ∨ ¬ v 11 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b36 : ¬ v 36 := u13x0 (d1559 v h) (neg2 b26) b80 b53 (neg2 b24) b62 (neg2 b42) b66 (neg2 b49) (neg2 b6) (neg2 b11) b63 b60
  have b40 : v 40 := u4x1 h.g5.c1039 b36 b60 b62
  have b47 : ¬ v 47 := u4x2 h.g3.c545 (neg2 b40) (neg2 b42) (neg2 b49)
  have b43 : v 43 := u4x0 h.g6.c1147 b47 b60 b62
  have b50 : v 50 := u9x0 (d1560 v h) (neg2 b40) (neg2 b26) b80 (neg2 b24) b62 (neg2 b42) b63 b60
  have b52 : ¬ v 52 := u4x3 h.g1.c254 (neg2 b3) (neg2 b6) (neg2 b50)
  have b56 : ¬ v 56 := u4x3 h.g3.c573 (neg2 b43) (neg2 b49) (neg2 b50)
  have b79 : ¬ v 79 := u4x2 h.g7.c1296 b52 b63 b56
  have b55 : v 55 := u4x2 h.g7.c1326 b53 b66 b56
  have b78 : v 78 := u3x0 h.g8.c1448 b79 b80
  have b51 : ¬ v 51 := u4x2 h.g0.c136 (neg2 b2) (neg2 b11) (neg2 b55)
  exact u3x3 h.g7.c1378 (neg2 b84) (neg2 b78) b51

theorem d1562 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 49 ∨ ¬ v 76 ∨ ¬ v 6 ∨ ¬ v 11 ∨ ¬ v 19 ∨ ¬ v 18 ∨ v 63 ∨ v 5 ∨ ¬ v 7 ∨ ¬ v 8 ∨ v 60 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b58 : v 58 := u1x0 (d1451 v h) 
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b74 : ¬ v 74 := u6x0 (d1546 v h) (neg2 b11) (neg2 b19) (neg2 b18) (neg2 b7) (neg2 b92)
  have b87 : ¬ v 87 := u3x0 h.g7.c1397 (neg2 b58) b5
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b42 : v 42 := u7x0 (d1556 v h) b66 b74 (neg2 b11) (neg2 b19) (neg2 b18) (neg2 b7)
  have b45 : ¬ v 45 := u13x0 (d1557 v h) (neg2 b42) b66 (neg2 b49) (neg2 b6) b74 (neg2 b11) b63 b5 (neg2 b7) (neg2 b8) b60 (neg2 b92)
  have b88 : ¬ v 88 := u3x0 h.g7.c1410 (neg2 b76) b45
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b53 : ¬ v 53 := u5x4 (d1495 v h) (neg2 b18) (neg2 b8) b60 b62
  have b22 : ¬ v 22 := u4x2 h.g0.c170 (neg2 b3) (neg2 b6) (neg2 b24)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b26 : v 26 := u4x1 h.g4.c851 b22 b60 (neg2 b68)
  exact u12x12 (d1561 v h) (neg2 b26) b80 b60 b53 (neg2 b24) b62 (neg2 b42) b66 (neg2 b49) (neg2 b6) (neg2 b11) b63

theorem d1563 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 6 ∨ ¬ v 11 ∨ v 63 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b22 : v 22 := u3x2 h.g7.c1349 (neg2 b81) (neg2 b66)
  have b23 : v 23 := u3x2 h.g7.c1374 (neg2 b84) (neg2 b66)
  have b24 : ¬ v 24 := u4x3 h.g0.c170 (neg2 b3) (neg2 b6) (neg2 b22)
  have b27 : ¬ v 27 := u4x3 h.g0.c52 (neg2 b2) (neg2 b11) (neg2 b23)
  exact u4x4 h.g4.c893 b24 b63 b27 (neg2 b68)

theorem d1564 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 6 ∨ ¬ v 11 ∨ v 63 ∨ v 5 ∨ ¬ v 7 ∨ ¬ v 8 ∨ v 60 ∨ v 75 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b66 : ¬ v 66 := u5x0 (d1563 v h) (neg2 b6) (neg2 b11) b63 (neg2 b68)
  have b65 : v 65 := u7x0 (d1541 v h) b63 b5 (neg2 b7) (neg2 b8) b75 (neg2 b92)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b15 : ¬ v 15 := u4x2 h.g0.c150 (neg2 b3) (neg2 b8) (neg2 b18)
  have b19 : v 19 := u4x1 h.g4.c770 b15 b60 (neg2 b65)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b49 : v 49 := u4x3 h.g6.c1215 b46 b66 (neg2 b76)
  exact u13x13 (d1562 v h) b66 (neg2 b49) (neg2 b76) (neg2 b6) (neg2 b11) (neg2 b19) (neg2 b18) b63 b5 (neg2 b7) (neg2 b8) b60 (neg2 b92)

theorem d1565 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 11 ∨ v 63 ∨ v 5 ∨ ¬ v 7 ∨ ¬ v 8 ∨ v 60 ∨ v 75 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b65 : v 65 := u7x0 (d1541 v h) b63 b5 (neg2 b7) (neg2 b8) b75 (neg2 b92)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b15 : ¬ v 15 := u4x2 h.g0.c150 (neg2 b3) (neg2 b8) (neg2 b18)
  have b19 : v 19 := u4x1 h.g4.c770 b15 b60 (neg2 b65)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b66 : ¬ v 66 := u5x0 (d1563 v h) (neg2 b6) (neg2 b11) b63 (neg2 b68)
  have b46 : v 46 := u10x0 (d1564 v h) (neg2 b6) (neg2 b11) b63 b5 (neg2 b7) (neg2 b8) b60 b75 (neg2 b92)
  have b43 : ¬ v 43 := u4x2 h.g1.c234 (neg2 b3) (neg2 b8) (neg2 b46)
  have b48 : ¬ v 48 := u4x3 h.g0.c122 (neg2 b7) (neg2 b11) (neg2 b46)
  have b45 : ¬ v 45 := u4x2 h.g1.c243 (neg2 b6) (neg2 b8) (neg2 b46)
  have b47 : ¬ v 47 := u4x3 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b46)
  have b77 : ¬ v 77 := u4x3 h.g6.c1154 b43 b47 b48
  have b49 : v 49 := u4x3 h.g6.c1191 b45 b63 b48
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  exact u13x13 (d1562 v h) b66 (neg2 b49) (neg2 b76) (neg2 b6) (neg2 b11) (neg2 b19) (neg2 b18) b63 b5 (neg2 b7) (neg2 b8) b60 (neg2 b92)

theorem d1566 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 73 ∨ ¬ v 76 ∨ ¬ v 42 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b45 : v 45 := u3x2 h.g7.c1410 (neg2 b88) (neg2 b76)
  have b38 : v 38 := u3x2 h.g7.c1409 (neg2 b88) (neg2 b73)
  exact u4x4 h.g3.c540 (neg2 b38) (neg2 b42) (neg2 b45) (neg2 b49)

theorem d1570 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 63 ∨ v 80 ∨ ¬ v 49 ∨ ¬ v 26 ∨ ¬ v 47 ∨ v 62 ∨ ¬ v 24 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b78 : ¬ v 78 := u3x1 h.g7.c1353 (neg2 b81) b50
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b52 : ¬ v 52 := u4x2 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b54)
  have b56 : ¬ v 56 := u4x3 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b54)
  exact u4x4 h.g7.c1296 b52 b63 (neg2 b79) b56

theorem d1572 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 37 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b15 : v 15 := u3x2 h.g7.c1348 (neg2 b81) (neg2 b63)
  have b16 : v 16 := u3x2 h.g7.c1373 (neg2 b84) (neg2 b63)
  exact u4x4 h.g1.c316 (neg2 b15) (neg2 b16) (neg2 b36) (neg2 b37)

theorem d1574 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 37 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b43 : v 43 := u3x2 h.g7.c1352 (neg2 b81) (neg2 b75)
  have b44 : v 44 := u3x2 h.g7.c1377 (neg2 b84) (neg2 b75)
  exact u4x4 h.g3.c526 (neg2 b36) (neg2 b37) (neg2 b43) (neg2 b44)

theorem d1575 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 63 ∨ v 52 ∨ v 45 ∨ ¬ v 47 ∨ ¬ v 54 ∨ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u3x0 h.g7.c1418 (neg2 b77) b45
  have b48 : v 48 := u4x2 h.g6.c1190 b45 b63 (neg2 b77)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b55 : ¬ v 55 := u4x3 h.g3.c586 (neg2 b47) (neg2 b48) (neg2 b54)
  have b79 : ¬ v 79 := u3x1 h.g7.c1411 (neg2 b88) b52
  have b80 : ¬ v 80 := u4x3 h.g7.c1298 b52 b63 b55
  exact u3x3 h.g8.c1448 b78 b79 b80

theorem d1577 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 26 ∨ ¬ v 24 ∨ ¬ v 47 ∨ v 50 ∨ v 62 ∨ v 60 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b45 : ¬ v 45 := u4x2 h.g2.c433 (neg2 b24) (neg2 b26) (neg2 b47)
  have b88 : ¬ v 88 := u3x0 h.g7.c1410 (neg2 b76) b45
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  have b52 : ¬ v 52 := u4x2 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b54)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b49 : v 49 := u4x3 h.g6.c1188 b45 b63 (neg2 b76)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b80 : v 80 := u9x2 (d1570 v h) b50 b63 (neg2 b49) (neg2 b26) (neg2 b47) b62 (neg2 b24) b60
  exact u3x3 h.g7.c1419 (neg2 b89) (neg2 b80) b52

theorem d1584 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 60 ∨ v 50 ∨ v 65 ∨ v 61 ∨ v 18 ∨ v 19 ∨ ¬ v 16 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b58 : v 58 := u1x0 (d1451 v h) 
  have b78 : ¬ v 78 := u3x1 h.g7.c1353 (neg2 b81) b50
  have b80 : ¬ v 80 := u4x3 h.g6.c1256 b50 b54 b60
  have b56 : v 56 := u4x3 h.g6.c1257 b50 b54 b60
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b52 : v 52 := u4x0 h.g7.c1312 b54 (neg2 b79) b65
  have b51 : v 51 := u4x0 h.g7.c1285 b54 (neg2 b79) b61
  have b5 : ¬ v 5 := u4x1 h.g0.c133 (neg2 b2) (neg2 b51) (neg2 b52)
  have b21 : ¬ v 21 := u4x1 h.g1.c368 (neg2 b16) (neg2 b51) (neg2 b56)
  have b64 : v 64 := u4x2 h.g3.c625 b5 (neg2 b58) b65
  exact u4x4 h.g4.c828 b18 b19 (neg2 b64) b21

theorem d1585 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 47 ∨ v 78 ∨ ¬ v 39 ∨ ¬ v 49 ∨ ¬ v 92 ∨ v 66 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b56 : ¬ v 56 := u4x3 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b54)
  have b53 : ¬ v 53 := u4x2 h.g3.c562 (neg2 b39) (neg2 b40) (neg2 b54)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b79 : ¬ v 79 := u4x2 h.g7.c1323 b53 b66 b56
  exact u3x3 h.g8.c1448 b78 b79 b80

theorem d1587 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 66 ∨ v 49 ∨ ¬ v 12 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b76 : ¬ v 76 := u4x2 h.g6.c1215 b46 b66 b49
  have b48 : v 48 := u4x2 h.g6.c1218 b46 b66 b49
  have b75 : v 75 := u3x0 h.g8.c1447 b76 b77
  have b43 : ¬ v 43 := u4x2 h.g1.c236 (neg2 b3) (neg2 b12) (neg2 b48)
  exact u3x3 h.g7.c1352 (neg2 b81) (neg2 b75) b43

theorem d1590 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 77 ∨ v 46 ∨ ¬ v 52 ∨ v 61 ∨ ¬ v 45 ∨ v 49 ∨ ¬ v 24 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b76 : ¬ v 76 := u4x2 h.g6.c1215 b46 b66 b49
  have b48 : v 48 := u4x2 h.g6.c1218 b46 b66 b49
  have b67 : v 67 := u4x2 h.g6.c1212 b46 b66 b49
  have b75 : v 75 := u3x0 h.g8.c1447 b76 b77
  have b55 : ¬ v 55 := u4x3 h.g3.c581 (neg2 b45) (neg2 b48) (neg2 b52)
  have b43 : v 43 := u3x2 h.g7.c1352 (neg2 b81) (neg2 b75)
  have b44 : v 44 := u3x2 h.g7.c1377 (neg2 b84) (neg2 b75)
  have b22 : ¬ v 22 := u4x0 h.g2.c422 (neg2 b24) (neg2 b43) (neg2 b45)
  have b51 : ¬ v 51 := u4x2 h.g3.c574 (neg2 b44) (neg2 b45) (neg2 b52)
  have b26 : v 26 := u4x1 h.g4.c854 b22 (neg2 b67) (neg2 b68)
  have b54 : v 54 := u4x1 h.g7.c1288 b51 b55 b61
  exact u4x4 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b52) (neg2 b54)

theorem d1594 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 45 ∨ ¬ v 89 ∨ ¬ v 46 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  exact u4x4 h.g0.c117 (neg2 b5) (neg2 b7) (neg2 b45) (neg2 b46)

theorem d1595 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 62 ∨ v 80 ∨ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b78 : ¬ v 78 := u3x1 h.g7.c1353 (neg2 b81) b50
  have b79 : ¬ v 79 := u4x2 h.g6.c1258 b50 b54 b62
  exact u3x3 h.g8.c1448 b78 b79 b80

theorem d1596 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 49 ∨ ¬ v 5 ∨ ¬ v 45 ∨ ¬ v 24 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b44 : ¬ v 44 := u4x2 h.g0.c112 (neg2 b2) (neg2 b5) (neg2 b45)
  have b23 : ¬ v 23 := u4x2 h.g0.c49 (neg2 b2) (neg2 b5) (neg2 b24)
  have b26 : v 26 := u4x1 h.g4.c878 b23 b59 (neg2 b68)
  have b47 : v 47 := u4x1 h.g6.c1176 b44 b59 b49
  exact u4x4 h.g2.c433 (neg2 b24) (neg2 b26) (neg2 b45) (neg2 b47)

theorem d1598 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 45 ∨ ¬ v 89 ∨ ¬ v 46 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : v 31 := u3x2 h.g7.c1416 (neg2 b89) (neg2 b71)
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  exact u4x4 h.g2.c495 (neg2 b31) (neg2 b32) (neg2 b45) (neg2 b46)

theorem d1605 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 15 ∨ ¬ v 16 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b36 : v 36 := u3x2 h.g7.c1351 (neg2 b81) (neg2 b72)
  have b37 : v 37 := u3x2 h.g7.c1376 (neg2 b84) (neg2 b72)
  exact u4x4 h.g1.c316 (neg2 b15) (neg2 b16) (neg2 b36) (neg2 b37)

theorem d1606 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 80 ∨ v 53 ∨ ¬ v 54 ∨ ¬ v 40 ∨ v 42 ∨ v 39 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : v 41 := u4x2 h.g6.c1110 b39 b66 b42
  have b55 : v 55 := u4x2 h.g7.c1325 b53 b66 (neg2 b80)
  exact u4x4 h.g3.c565 (neg2 b40) (neg2 b41) (neg2 b54) (neg2 b55)

theorem d1607 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 15 ∨ ¬ v 16 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b22 : v 22 := u3x2 h.g7.c1349 (neg2 b81) (neg2 b66)
  have b23 : v 23 := u3x2 h.g7.c1374 (neg2 b84) (neg2 b66)
  exact u4x4 h.g1.c274 (neg2 b15) (neg2 b16) (neg2 b22) (neg2 b23)

theorem d1611 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 59 ∨ v 60 ∨ ¬ v 16 ∨ v 62 ∨ ¬ v 15 ∨ ¬ v 14 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b50 : v 50 := u4x0 h.g6.c1255 b54 b60 b62
  have b56 : ¬ v 56 := u4x3 h.g1.c258 (neg2 b3) (neg2 b14) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g1.c358 (neg2 b15) (neg2 b16) (neg2 b50)
  exact u4x4 h.g7.c1284 b51 b54 b59 b56

theorem d1616 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 72 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b37 : v 37 := u3x2 h.g7.c1376 (neg2 b84) (neg2 b72)
  have b36 : v 36 := u3x2 h.g7.c1351 (neg2 b81) (neg2 b72)
  have b50 : v 50 := u3x2 h.g7.c1353 (neg2 b81) (neg2 b78)
  have b51 : v 51 := u3x2 h.g7.c1378 (neg2 b84) (neg2 b78)
  exact u4x4 h.g3.c547 (neg2 b36) (neg2 b37) (neg2 b50) (neg2 b51)

theorem d1617 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 54 ∨ ¬ v 88 ∨ v 61 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b52 : v 52 := u3x2 h.g7.c1411 (neg2 b88) (neg2 b79)
  have b51 : v 51 := u4x0 h.g7.c1285 b54 (neg2 b79) b61
  exact u4x4 h.g0.c133 (neg2 b2) (neg2 b5) (neg2 b51) (neg2 b52)

theorem d1619 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 88 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b38 : v 38 := u3x2 h.g7.c1409 (neg2 b88) (neg2 b73)
  have b39 : ¬ v 39 := u4x3 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b38)
  have b42 : ¬ v 42 := u4x3 h.g0.c225 (neg2 b6) (neg2 b14) (neg2 b38)
  exact u4x4 h.g6.c1107 b39 b66 (neg2 b73) b42

theorem d1620 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 7 ∨ ¬ v 55 ∨ ¬ v 19 ∨ v 61 ∨ ¬ v 53 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b40 : ¬ v 40 := u4x3 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39)
  have b37 : ¬ v 37 := u4x2 h.g0.c92 (neg2 b2) (neg2 b7) (neg2 b39)
  have b41 : ¬ v 41 := u4x1 h.g3.c563 (neg2 b39) (neg2 b53) (neg2 b55)
  exact u4x4 h.g5.c1072 b37 b40 b41 b61

theorem d1622 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 71 ∨ ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b29 : ¬ v 29 := u4x2 h.g0.c195 (neg2 b3) (neg2 b14) (neg2 b35)
  have b31 : ¬ v 31 := u4x2 h.g0.c204 (neg2 b6) (neg2 b14) (neg2 b35)
  have b69 : ¬ v 69 := u3x1 h.g7.c1350 (neg2 b81) b29
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d1625 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 5 ∨ ¬ v 88 ∨ ¬ v 26 ∨ ¬ v 24 ∨ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b30 : ¬ v 30 := u4x2 h.g0.c70 (neg2 b2) (neg2 b5) (neg2 b31)
  have b33 : ¬ v 33 := u4x3 h.g1.c391 (neg2 b24) (neg2 b26) (neg2 b31)
  exact u4x4 h.g5.c961 b30 b33 (neg2 b70) b61

theorem d1628 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 60 ∨ v 54 ∨ v 61 ∨ ¬ v 53 ∨ v 8 ∨ ¬ v 18 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u1x0 (d1451 v h) 
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b57 : v 57 := u1x0 (d1452 v h) 
  have b63 : v 63 := u2x1 h.g7.c1396 (neg2 b87)
  have b5 : v 5 := u3x2 h.g7.c1397 (neg2 b87) (neg2 b58)
  have b6 : v 6 := u3x2 h.g7.c1398 (neg2 b87) (neg2 b57)
  have b16 : v 16 := u3x2 h.g7.c1373 (neg2 b84) (neg2 b63)
  have b7 : ¬ v 7 := u4x1 h.g0.c29 (neg2 b2) (neg2 b16) (neg2 b18)
  have b51 : ¬ v 51 := u4x2 h.g1.c365 (neg2 b16) (neg2 b18) (neg2 b53)
  have b13 : v 13 := u4x3 h.g3.c648 b7 b66 (neg2 b60)
  have b59 : v 59 := u4x2 h.g6.c1282 b51 b54 b61
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  exact u4x4 h.g4.c738 b8 (neg2 b57) (neg2 b59) b14

theorem d1631 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 13 ∨ ¬ v 14 ∨ v 67 ∨ ¬ v 5 ∨ ¬ v 88 ∨ ¬ v 92 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b42 : v 42 := u4x3 h.g6.c1104 b39 b66 b67
  have b36 : ¬ v 36 := u4x2 h.g0.c216 (neg2 b3) (neg2 b14) (neg2 b42)
  have b38 : ¬ v 38 := u4x2 h.g0.c99 (neg2 b5) (neg2 b13) (neg2 b42)
  have b72 : ¬ v 72 := u3x1 h.g7.c1351 (neg2 b81) b36
  have b73 : ¬ v 73 := u3x1 h.g7.c1409 (neg2 b88) b38
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d1634 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 34 ∨ v 70 ∨ v 62 ∨ ¬ v 26 ∨ ¬ v 24 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b69 : ¬ v 69 := u3x1 h.g7.c1350 (neg2 b81) b29
  have b33 : v 33 := u4x1 h.g5.c937 b29 b34 b62
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b31 : ¬ v 31 := u4x2 h.g1.c391 (neg2 b24) (neg2 b26) (neg2 b33)
  exact u3x3 h.g7.c1416 (neg2 b89) (neg2 b71) b31

theorem d1635 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 67 ∨ ¬ v 14 ∨ ¬ v 18 ∨ v 66 ∨ ¬ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b32 : ¬ v 32 := u4x3 h.g1.c297 (neg2 b15) (neg2 b18) (neg2 b29)
  have b35 : ¬ v 35 := u4x3 h.g0.c195 (neg2 b3) (neg2 b14) (neg2 b29)
  exact u4x4 h.g5.c996 b32 b66 b67 b35

theorem d1636 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 29 ∨ v 62 ∨ ¬ v 26 ∨ ¬ v 52 ∨ ¬ v 24 ∨ ¬ v 89 ∨ ¬ v 55 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b69 : ¬ v 69 := u3x1 h.g7.c1350 (neg2 b81) b29
  have b34 : v 34 := u7x1 (d1634 v h) b29 b70 b62 (neg2 b26) (neg2 b24) (neg2 b89)
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b31 : ¬ v 31 := u4x0 h.g2.c518 (neg2 b34) (neg2 b52) (neg2 b55)
  exact u3x3 h.g7.c1416 (neg2 b89) (neg2 b71) b31

theorem d1638 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 70 ∨ ¬ v 40 ∨ ¬ v 42 ∨ ¬ v 19 ∨ ¬ v 18 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b32 : ¬ v 32 := u4x2 h.g1.c310 (neg2 b18) (neg2 b19) (neg2 b33)
  have b35 : ¬ v 35 := u4x1 h.g2.c482 (neg2 b33) (neg2 b40) (neg2 b42)
  exact u4x4 h.g5.c999 b32 b66 (neg2 b70) b35

theorem d1641 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 40 ∨ ¬ v 42 ∨ v 46 ∨ ¬ v 13 ∨ v 61 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b49 : v 49 := u4x3 h.g6.c1218 b46 b66 b48
  have b47 : ¬ v 47 := u4x2 h.g3.c545 (neg2 b40) (neg2 b42) (neg2 b49)
  have b44 : ¬ v 44 := u4x2 h.g0.c116 (neg2 b2) (neg2 b13) (neg2 b49)
  exact u4x4 h.g6.c1180 b44 b47 b48 b61

theorem d1645 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 47 ∨ v 77 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b75 : ¬ v 75 := u3x1 h.g7.c1352 (neg2 b81) b43
  have b76 : ¬ v 76 := u4x2 h.g6.c1150 b43 b47 b62
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d1647 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 48 ∨ v 46 ∨ v 74 ∨ v 39 ∨ ¬ v 13 ∨ v 62 ∨ v 61 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b72 : ¬ v 72 := u3x1 h.g7.c1351 (neg2 b81) b36
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b40 : v 40 := u4x1 h.g5.c1042 b36 (neg2 b73) b62
  have b42 : v 42 := u4x3 h.g6.c1107 b39 b66 (neg2 b73)
  exact u7x7 (d1641 v h) b48 (neg2 b40) (neg2 b42) b46 (neg2 b13) b61 b66

theorem d1653 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 40 ∨ ¬ v 42 ∨ v 77 ∨ v 46 ∨ v 62 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b75 : ¬ v 75 := u3x1 h.g7.c1352 (neg2 b81) b43
  have b47 : v 47 := u4x1 (d1645 v h) b43 b77 b62
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b49 : ¬ v 49 := u4x3 h.g3.c545 (neg2 b40) (neg2 b42) (neg2 b47)
  exact u4x4 h.g6.c1215 b46 b66 (neg2 b76) b49

theorem d1655 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 14 ∨ v 77 ∨ v 46 ∨ ¬ v 16 ∨ v 66 ∨ ¬ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b44 : ¬ v 44 := u4x3 h.g1.c337 (neg2 b15) (neg2 b16) (neg2 b43)
  have b49 : ¬ v 49 := u4x3 h.g1.c237 (neg2 b3) (neg2 b14) (neg2 b43)
  have b75 : ¬ v 75 := u3x1 h.g7.c1377 (neg2 b84) b44
  have b76 : ¬ v 76 := u4x2 h.g6.c1215 b46 b66 b49
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d1658 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 70 ∨ ¬ v 14 ∨ ¬ v 18 ∨ v 66 ∨ ¬ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b32 : ¬ v 32 := u4x3 h.g1.c297 (neg2 b15) (neg2 b18) (neg2 b29)
  have b35 : ¬ v 35 := u4x3 h.g0.c195 (neg2 b3) (neg2 b14) (neg2 b29)
  exact u4x4 h.g5.c999 b32 b66 (neg2 b70) b35

theorem d1672 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 54 ∨ v 79 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b78 : ¬ v 78 := u3x1 h.g7.c1353 (neg2 b81) b50
  have b80 : ¬ v 80 := u4x3 h.g6.c1256 b50 b54 b60
  exact u3x3 h.g8.c1448 b78 b79 b80

theorem d1676 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 76 ∨ v 46 ∨ ¬ v 55 ∨ v 66 ∨ ¬ v 54 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b75 : ¬ v 75 := u3x1 h.g7.c1352 (neg2 b81) b43
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b48 : v 48 := u4x2 h.g6.c1217 b46 b66 (neg2 b77)
  have b47 : v 47 := u4x1 h.g6.c1148 b43 b60 (neg2 b77)
  exact u4x4 h.g3.c586 (neg2 b47) (neg2 b48) (neg2 b54) (neg2 b55)

theorem d1680 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 33 ∨ v 70 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b69 : ¬ v 69 := u3x1 h.g7.c1350 (neg2 b81) b29
  have b71 : ¬ v 71 := u4x3 h.g5.c932 b29 b33 b60
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d1681 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 70 ∨ v 59 ∨ ¬ v 16 ∨ ¬ v 15 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b29 : v 29 := u4x0 (d1680 v h) b33 b70 b60
  have b30 : ¬ v 30 := u4x3 h.g1.c295 (neg2 b15) (neg2 b16) (neg2 b29)
  have b69 : ¬ v 69 := u3x1 h.g7.c1375 (neg2 b84) b30
  have b71 : ¬ v 71 := u4x3 h.g5.c959 b30 b33 b59
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d1682 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 16 ∨ ¬ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b29 : v 29 := u3x2 h.g7.c1350 (neg2 b81) (neg2 b69)
  have b30 : v 30 := u3x2 h.g7.c1375 (neg2 b84) (neg2 b69)
  exact u4x4 h.g1.c295 (neg2 b15) (neg2 b16) (neg2 b29) (neg2 b30)

theorem d1685 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 53 ∨ ¬ v 56 ∨ ¬ v 6 ∨ v 64 ∨ ¬ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b45 : ¬ v 45 := u4x2 h.g1.c243 (neg2 b6) (neg2 b8) (neg2 b46)
  have b49 : ¬ v 49 := u4x1 h.g3.c585 (neg2 b46) (neg2 b53) (neg2 b56)
  exact u4x4 h.g6.c1185 b45 b63 b64 b49

theorem d1686 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 46 ∨ v 66 ∨ ¬ v 11 ∨ ¬ v 5 ∨ v 64 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b48 : v 48 := u4x2 h.g6.c1218 b46 b66 b49
  have b45 : v 45 := u4x0 h.g6.c1185 b63 b64 b49
  exact u4x4 h.g0.c119 (neg2 b5) (neg2 b11) (neg2 b45) (neg2 b48)

theorem d1687 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 8 ∨ v 52 ∨ v 64 ∨ ¬ v 91 ∨ v 32 ∨ v 63 ∨ ¬ v 69 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b57 : v 57 := u1x0 (d1452 v h) 
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b58 : v 58 := u1x0 (d1451 v h) 
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b56 : v 56 := u4x3 h.g7.c1293 b52 b63 b64
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u2x0 h.g7.c1404 b64
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b80 : ¬ v 80 := u3x1 h.g7.c1419 (neg2 b89) b52
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b30 : v 30 := u3x2 h.g7.c1375 (neg2 b84) (neg2 b69)
  have b68 : v 68 := u4x3 h.g5.c1009 b32 (neg2 b69) b34
  have b35 : v 35 := u4x3 h.g5.c1011 b32 (neg2 b69) b34
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b14 : ¬ v 14 := u4x1 h.g0.c195 (neg2 b3) (neg2 b29) (neg2 b35)
  have b13 : ¬ v 13 := u4x1 h.g0.c74 (neg2 b2) (neg2 b30) (neg2 b35)
  have b51 : ¬ v 51 := u4x2 h.g2.c515 (neg2 b30) (neg2 b35) (neg2 b56)
  have b6 : v 6 := u4x0 h.g4.c708 (neg2 b57) b64 b14
  have b5 : v 5 := u4x0 h.g3.c627 (neg2 b58) b64 b13
  have b78 : ¬ v 78 := u3x1 h.g7.c1378 (neg2 b84) b51
  have b7 : ¬ v 7 := u4x1 h.g0.c12 (neg2 b5) (neg2 b6) (neg2 b8)
  have b22 : ¬ v 22 := u4x2 h.g0.c170 (neg2 b3) (neg2 b6) (neg2 b24)
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b60 : ¬ v 60 := u4x2 h.g3.c657 b7 (neg2 b58) b13
  have b11 : v 11 := u4x2 h.g3.c660 b7 (neg2 b58) b13
  have b66 : ¬ v 66 := u4x1 h.g4.c845 b22 (neg2 b67) (neg2 b68)
  have b53 : v 53 := u3x2 h.g8.c1436 (neg2 b91) (neg2 b79)
  have b46 : ¬ v 46 := u7x0 (d1685 v h) (neg2 b53) (neg2 b56) (neg2 b6) b64 (neg2 b8) b63
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b49 : v 49 := u7x0 (d1686 v h) b46 b66 (neg2 b11) (neg2 b5) b64 b63
  have b43 : ¬ v 43 := u4x2 h.g2.c489 (neg2 b29) (neg2 b35) (neg2 b49)
  have b75 : ¬ v 75 := u3x1 h.g7.c1352 (neg2 b81) b43
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b45 : v 45 := u3x2 h.g7.c1418 (neg2 b89) (neg2 b77)
  have b47 : v 47 := u4x1 h.g6.c1148 b43 b60 (neg2 b77)
  exact u6x6 (d1551 v h) (neg2 b24) (neg2 b47) (neg2 b45) (neg2 b6) b60 (neg2 b68)

theorem d1688 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 30 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b22 : v 22 := u3x2 h.g7.c1349 (neg2 b81) (neg2 b66)
  have b23 : v 23 := u3x2 h.g7.c1374 (neg2 b84) (neg2 b66)
  exact u4x4 h.g1.c379 (neg2 b22) (neg2 b23) (neg2 b29) (neg2 b30)

theorem d1689 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 22 ∨ v 64 ∨ v 63 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b24 : ¬ v 24 := u4x3 h.g0.c170 (neg2 b3) (neg2 b6) (neg2 b22)
  have b31 : ¬ v 31 := u4x3 h.g0.c191 (neg2 b3) (neg2 b6) (neg2 b29)
  have b28 : v 28 := u4x3 h.g4.c888 b24 b63 b64
  have b35 : v 35 := u4x3 h.g5.c969 b31 b63 b64
  exact u4x4 h.g1.c384 (neg2 b22) (neg2 b28) (neg2 b29) (neg2 b35)

theorem d1690 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 64 ∨ ¬ v 67 ∨ v 63 ∨ ¬ v 69 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b57 : v 57 := u1x0 (d1452 v h) 
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b6 : ¬ v 6 := u5x0 (d1689 v h) (neg2 b22) b64 b63 (neg2 b29)
  have b14 : v 14 := u4x3 h.g4.c708 b6 (neg2 b57) b64
  have b35 : ¬ v 35 := u4x3 h.g0.c195 (neg2 b3) (neg2 b14) (neg2 b29)
  have b28 : ¬ v 28 := u4x3 h.g0.c174 (neg2 b3) (neg2 b14) (neg2 b22)
  have b31 : v 31 := u4x0 h.g5.c978 (neg2 b69) b64 b35
  have b24 : v 24 := u4x0 h.g4.c891 b63 (neg2 b67) b28
  exact u4x4 h.g1.c380 (neg2 b22) (neg2 b24) (neg2 b29) (neg2 b31)

theorem d1693 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 31 ∨ ¬ v 34 ∨ v 61 ∨ ¬ v 30 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b48 : ¬ v 48 := u4x3 h.g2.c497 (neg2 b31) (neg2 b34) (neg2 b45)
  have b47 : ¬ v 47 := u4x3 h.g2.c433 (neg2 b24) (neg2 b26) (neg2 b45)
  have b44 : ¬ v 44 := u4x2 h.g2.c490 (neg2 b30) (neg2 b31) (neg2 b45)
  exact u4x4 h.g6.c1180 b44 b47 b48 b61

theorem d1694 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 31 ∨ ¬ v 14 ∨ v 64 ∨ v 63 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b56 : ¬ v 56 := u4x3 h.g1.c258 (neg2 b3) (neg2 b14) (neg2 b50)
  have b52 : ¬ v 52 := u4x3 h.g2.c506 (neg2 b29) (neg2 b31) (neg2 b50)
  exact u4x4 h.g7.c1293 b52 b63 b64 b56

theorem d1695 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 50 ∨ ¬ v 26 ∨ ¬ v 31 ∨ ¬ v 34 ∨ ¬ v 14 ∨ v 61 ∨ v 64 ∨ ¬ v 91 ∨ v 63 ∨ ¬ v 30 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b58 : v 58 := u1x0 (d1451 v h) 
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b5 : ¬ v 5 := u4x1 h.g0.c70 (neg2 b2) (neg2 b30) (neg2 b31)
  have b13 : v 13 := u4x3 h.g3.c627 b5 (neg2 b58) b64
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u2x0 h.g7.c1404 b64
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b45 : ¬ v 45 := u7x0 (d1693 v h) (neg2 b24) (neg2 b26) (neg2 b31) (neg2 b34) b61 (neg2 b30)
  have b77 : ¬ v 77 := u4x3 h.g6.c1184 b45 b63 b64
  have b49 : v 49 := u4x3 h.g6.c1185 b45 b63 b64
  have b43 : ¬ v 43 := u4x2 h.g1.c237 (neg2 b3) (neg2 b14) (neg2 b49)
  have b75 : ¬ v 75 := u3x1 h.g7.c1352 (neg2 b81) b43
  have b47 : v 47 := u4x1 (d1645 v h) b43 b77 b62
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b60 : v 60 := u8x6 (d1577 v h) b63 (neg2 b26) (neg2 b24) (neg2 b47) b50 b62 (neg2 b76)
  have b7 : ¬ v 7 := u4x0 h.g0.c123 (neg2 b13) (neg2 b46) (neg2 b49)
  exact u3x3 h.g8.c1430 (neg2 b91) (neg2 b60) b7

theorem d1696 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 64 ∨ ¬ v 91 ∨ v 32 ∨ v 63 ∨ ¬ v 69 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b58 : v 58 := u1x0 (d1451 v h) 
  have b57 : v 57 := u1x0 (d1452 v h) 
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b22 : ¬ v 22 := u6x0 (d1690 v h) b64 (neg2 b67) b63 (neg2 b69) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u2x0 h.g7.c1404 b64
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b30 : v 30 := u3x2 h.g7.c1375 (neg2 b84) (neg2 b69)
  have b66 : ¬ v 66 := u3x0 (d1688 v h) (neg2 b30) (neg2 b29)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b14 : v 14 := u4x3 h.g4.c708 b6 (neg2 b57) b64
  have b35 : ¬ v 35 := u4x3 h.g0.c195 (neg2 b3) (neg2 b14) (neg2 b29)
  have b34 : v 34 := u4x2 h.g5.c1011 b32 (neg2 b69) b35
  have b31 : v 31 := u4x0 h.g5.c978 (neg2 b69) b64 b35
  have b12 : ¬ v 12 := u4x1 h.g0.c194 (neg2 b3) (neg2 b29) (neg2 b34)
  have b11 : ¬ v 11 := u4x1 h.g0.c73 (neg2 b2) (neg2 b30) (neg2 b34)
  have b5 : ¬ v 5 := u4x1 h.g0.c70 (neg2 b2) (neg2 b30) (neg2 b31)
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b13 : v 13 := u4x3 h.g3.c627 b5 (neg2 b58) b64
  have b26 : v 26 := u4x1 h.g4.c853 b22 (neg2 b67) b62
  have b50 : ¬ v 50 := u6x0 (d1694 v h) (neg2 b31) (neg2 b14) b64 b63 (neg2 b29)
  have b24 : ¬ v 24 := u11x0 (d1695 v h) b50 (neg2 b26) (neg2 b31) (neg2 b34) (neg2 b14) b61 b64 (neg2 b91) b63 (neg2 b30)
  have b68 : ¬ v 68 := u4x3 h.g4.c887 b24 b63 b64
  have b8 : v 8 := u4x0 h.g4.c739 (neg2 b57) b12 b68
  have b7 : v 7 := u4x0 h.g3.c649 b66 b11 b68
  exact u4x4 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8) (neg2 b14)

theorem d1697 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 5 ∨ v 13 ∨ v 14 ∨ ¬ v 6 ∨ ¬ v 30 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b57 : v 57 := u1x0 (d1452 v h) 
  have b58 : v 58 := u1x0 (d1451 v h) 
  have b12 : ¬ v 12 := u4x1 h.g0.c194 (neg2 b3) (neg2 b29) (neg2 b34)
  have b11 : ¬ v 11 := u4x1 h.g0.c73 (neg2 b2) (neg2 b30) (neg2 b34)
  have b8 : v 8 := u4x0 h.g4.c741 (neg2 b57) b12 b14
  have b7 : v 7 := u4x0 h.g3.c660 (neg2 b58) b11 b13
  exact u4x4 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d1698 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 50 ∨ ¬ v 12 ∨ ¬ v 26 ∨ ¬ v 24 ∨ ¬ v 6 ∨ v 64 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b52 : v 52 := u4x0 h.g7.c1293 b63 b64 b56
  have b55 : ¬ v 55 := u4x3 h.g1.c266 (neg2 b6) (neg2 b12) (neg2 b52)
  have b54 : ¬ v 54 := u4x3 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b52)
  exact u4x4 h.g6.c1263 b50 b54 b55 b56

theorem d1700 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 35 ∨ v 64 ∨ v 63 ∨ ¬ v 30 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : v 58 := u1x0 (d1451 v h) 
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b13 : ¬ v 13 := u4x1 h.g0.c74 (neg2 b2) (neg2 b30) (neg2 b35)
  have b5 : v 5 := u4x0 h.g3.c627 (neg2 b58) b64 b13
  have b45 : ¬ v 45 := u4x3 h.g0.c112 (neg2 b2) (neg2 b5) (neg2 b44)
  have b49 : ¬ v 49 := u4x3 h.g2.c494 (neg2 b30) (neg2 b35) (neg2 b44)
  exact u4x4 h.g6.c1185 b45 b63 b64 b49

theorem d1702 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 51 ∨ v 50 ∨ v 62 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b80 : ¬ v 80 := u4x3 h.g6.c1283 b51 b54 b59
  exact u4x4 (d1595 v h) b50 b62 b80 b54

theorem d1703 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 62 ∨ v 59 ∨ v 44 ∨ ¬ v 35 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : v 49 := u4x3 h.g6.c1176 b44 b47 b59
  have b77 : ¬ v 77 := u4x3 h.g6.c1175 b44 b47 b59
  have b43 : ¬ v 43 := u4x2 h.g2.c489 (neg2 b29) (neg2 b35) (neg2 b49)
  exact u4x4 (d1645 v h) b43 b47 b77 b62

theorem d1705 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ ¬ v 12 ∨ ¬ v 26 ∨ ¬ v 24 ∨ ¬ v 6 ∨ v 64 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b52 : v 52 := u4x0 h.g7.c1293 b63 b64 b56
  have b50 : v 50 := u8x1 (d1698 v h) b56 (neg2 b12) (neg2 b26) (neg2 b24) (neg2 b6) b64 b63
  exact u4x4 h.g1.c254 (neg2 b3) (neg2 b6) (neg2 b50) (neg2 b52)

theorem d1706 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ v 51 ∨ ¬ v 12 ∨ ¬ v 7 ∨ ¬ v 26 ∨ ¬ v 24 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b78 : ¬ v 78 := u3x1 h.g7.c1378 (neg2 b84) b51
  have b55 : ¬ v 55 := u4x3 h.g1.c266 (neg2 b6) (neg2 b12) (neg2 b52)
  have b53 : ¬ v 53 := u4x3 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b52)
  have b54 : ¬ v 54 := u4x3 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b52)
  have b80 : ¬ v 80 := u4x3 h.g7.c1289 b51 b54 b55
  have b79 : ¬ v 79 := u3x1 h.g8.c1436 (neg2 b91) b53
  exact u3x3 h.g8.c1448 b78 b79 b80

theorem d1707 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 53 ∨ ¬ v 56 ∨ v 75 ∨ v 64 ∨ ¬ v 91 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b77 : ¬ v 77 := u4x3 h.g6.c1184 b45 b63 b64
  have b49 : v 49 := u4x3 h.g6.c1185 b45 b63 b64
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b46 : ¬ v 46 := u4x0 h.g3.c585 (neg2 b49) (neg2 b53) (neg2 b56)
  exact u3x3 h.g8.c1435 (neg2 b91) (neg2 b76) b46

theorem d1708 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 26 ∨ ¬ v 24 ∨ v 14 ∨ ¬ v 35 ∨ ¬ v 6 ∨ v 64 ∨ ¬ v 91 ∨ v 63 ∨ ¬ v 30 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b58 : v 58 := u1x0 (d1451 v h) 
  have b57 : v 57 := u1x0 (d1452 v h) 
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b44 : ¬ v 44 := u5x0 (d1700 v h) (neg2 b35) b64 b63 (neg2 b30)
  have b75 : ¬ v 75 := u3x1 h.g7.c1377 (neg2 b84) b44
  have b13 : ¬ v 13 := u4x1 h.g0.c74 (neg2 b2) (neg2 b30) (neg2 b35)
  have b5 : v 5 := u4x0 h.g3.c627 (neg2 b58) b64 b13
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u2x0 h.g7.c1404 b64
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b12 : v 12 := u4x2 h.g4.c741 b8 (neg2 b57) b14
  have b56 : v 56 := u7x0 (d1705 v h) (neg2 b12) (neg2 b26) (neg2 b24) (neg2 b6) b64 b63
  have b51 : ¬ v 51 := u4x2 h.g2.c515 (neg2 b30) (neg2 b35) (neg2 b56)
  have b78 : ¬ v 78 := u3x1 h.g7.c1378 (neg2 b84) b51
  have b52 : ¬ v 52 := u9x0 (d1706 v h) b51 (neg2 b12) (neg2 b7) (neg2 b26) (neg2 b24) (neg2 b5) (neg2 b6) (neg2 b91)
  have b80 : ¬ v 80 := u3x1 h.g7.c1419 (neg2 b89) b52
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b53 : v 53 := u3x2 h.g8.c1436 (neg2 b91) (neg2 b79)
  have b45 : v 45 := u7x0 (d1707 v h) (neg2 b53) (neg2 b56) b75 b64 (neg2 b91) b63
  have b47 : ¬ v 47 := u4x3 h.g2.c433 (neg2 b24) (neg2 b26) (neg2 b45)
  have b46 : ¬ v 46 := u4x3 h.g0.c117 (neg2 b5) (neg2 b7) (neg2 b45)
  have b77 : ¬ v 77 := u4x3 h.g6.c1175 b44 b47 b59
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d1709 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ ¬ v 91 ∨ v 32 ∨ v 63 ∨ ¬ v 69 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b58 : v 58 := u1x0 (d1451 v h) 
  have b57 : v 57 := u1x0 (d1452 v h) 
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b30 : v 30 := u3x2 h.g7.c1375 (neg2 b84) (neg2 b69)
  have b22 : ¬ v 22 := u6x0 (d1690 v h) b64 (neg2 b67) b63 (neg2 b69) (neg2 b29)
  have b6 : v 6 := u7x0 (d1696 v h) b64 (neg2 b91) b32 b63 (neg2 b69) (neg2 b29)
  have b31 : ¬ v 31 := u4x3 h.g0.c191 (neg2 b3) (neg2 b6) (neg2 b29)
  have b35 : v 35 := u4x3 h.g5.c969 b31 b63 b64
  have b14 : ¬ v 14 := u4x1 h.g0.c195 (neg2 b3) (neg2 b29) (neg2 b35)
  have b13 : ¬ v 13 := u4x1 h.g0.c74 (neg2 b2) (neg2 b30) (neg2 b35)
  have b5 : v 5 := u4x0 h.g3.c627 (neg2 b58) b64 b13
  have b34 : ¬ v 34 := u7x0 (d1697 v h) (neg2 b5) b13 b14 (neg2 b6) (neg2 b30) (neg2 b29)
  have b68 : v 68 := u4x3 h.g5.c1009 b32 (neg2 b69) b34
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b26 : v 26 := u4x1 h.g4.c854 b22 (neg2 b67) (neg2 b68)
  have b7 : ¬ v 7 := u10x0 (d1708 v h) (neg2 b26) (neg2 b24) b14 (neg2 b35) (neg2 b6) b64 (neg2 b91) b63 (neg2 b30)
  have b60 : ¬ v 60 := u4x2 h.g3.c657 b7 (neg2 b58) b13
  have b11 : v 11 := u4x2 h.g3.c660 b7 (neg2 b58) b13
  have b12 : ¬ v 12 := u4x3 h.g0.c14 (neg2 b5) (neg2 b11) (neg2 b6)
  have b8 : v 8 := u4x0 h.g4.c741 (neg2 b57) b12 b14
  have b52 : v 52 := u9x2 (d1687 v h) b34 (neg2 b8) b64 (neg2 b91) b32 b63 (neg2 b69) (neg2 b29)
  have b50 : ¬ v 50 := u4x2 h.g1.c254 (neg2 b3) (neg2 b6) (neg2 b52)
  have b54 : ¬ v 54 := u4x3 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b52)
  have b53 : ¬ v 53 := u4x3 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b52)
  have b79 : v 79 := u4x2 (d1672 v h) b50 b54 b60
  exact u3x3 h.g8.c1436 (neg2 b91) (neg2 b79) b53

theorem d1710 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 44 ∨ v 47 ∨ ¬ v 56 ∨ ¬ v 53 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : v 49 := u4x3 h.g6.c1179 b44 b47 (neg2 b76)
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  exact u4x4 h.g3.c585 (neg2 b46) (neg2 b49) (neg2 b53) (neg2 b56)

theorem d1711 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 47 ∨ v 60 ∨ ¬ v 89 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b45 : v 45 := u3x2 h.g7.c1418 (neg2 b89) (neg2 b77)
  have b43 : v 43 := u4x0 h.g6.c1148 b47 b60 (neg2 b77)
  exact u4x4 h.g1.c233 (neg2 b3) (neg2 b6) (neg2 b43) (neg2 b45)

theorem d1712 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 30 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b43 : v 43 := u3x2 h.g7.c1352 (neg2 b81) (neg2 b75)
  have b44 : v 44 := u3x2 h.g7.c1377 (neg2 b84) (neg2 b75)
  exact u4x4 h.g2.c484 (neg2 b29) (neg2 b30) (neg2 b43) (neg2 b44)

theorem d1724 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 8 ∨ ¬ v 88 ∨ ¬ v 6 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x2 h.g8.c1430 (neg2 b91) (neg2 b60)
  have b5 : v 5 := u3x2 h.g7.c1405 (neg2 b88) (neg2 b60)
  exact u4x4 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d1725 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 41 ∨ ¬ v 8 ∨ ¬ v 6 ∨ v 63 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b39 : v 39 := u4x0 h.g6.c1110 b66 b41 b42
  have b38 : v 38 := u4x0 h.g5.c1083 b63 b41 b42
  exact u4x4 h.g0.c222 (neg2 b6) (neg2 b8) (neg2 b38) (neg2 b39)

theorem d1729 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 8 ∨ ¬ v 88 ∨ ¬ v 6 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b39 : v 39 := u3x2 h.g8.c1434 (neg2 b91) (neg2 b73)
  have b38 : v 38 := u3x2 h.g7.c1409 (neg2 b88) (neg2 b73)
  exact u4x4 h.g0.c222 (neg2 b6) (neg2 b8) (neg2 b38) (neg2 b39)

theorem d1730 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 19 ∨ ¬ v 35 ∨ v 73 ∨ v 60 ∨ ¬ v 8 ∨ ¬ v 6 ∨ ¬ v 18 ∨ v 63 ∨ ¬ v 30 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b66 : ¬ v 66 := u3x0 (d1688 v h) (neg2 b30) (neg2 b29)
  have b42 : v 42 := u6x0 (d1725 v h) b41 (neg2 b8) (neg2 b6) b63 b66
  have b37 : ¬ v 37 := u4x2 h.g2.c473 (neg2 b30) (neg2 b35) (neg2 b42)
  have b36 : ¬ v 36 := u4x2 h.g2.c468 (neg2 b29) (neg2 b35) (neg2 b42)
  have b72 : ¬ v 72 := u3x1 h.g7.c1376 (neg2 b84) b37
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b39 : v 39 := u4x0 h.g6.c1109 b66 b41 (neg2 b74)
  have b40 : v 40 := u4x1 h.g5.c1040 b36 b60 (neg2 b74)
  exact u4x4 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39) (neg2 b40)

theorem d1732 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 30 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b50 : v 50 := u3x2 h.g7.c1353 (neg2 b81) (neg2 b78)
  have b51 : v 51 := u3x2 h.g7.c1378 (neg2 b84) (neg2 b78)
  exact u4x4 h.g2.c505 (neg2 b29) (neg2 b30) (neg2 b50) (neg2 b51)

theorem d1733 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 6 ∨ v 55 ∨ ¬ v 50 ∨ ¬ v 69 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b57 : v 57 := u1x0 (d1452 v h) 
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b30 : v 30 := u3x2 h.g7.c1375 (neg2 b84) (neg2 b69)
  have b66 : ¬ v 66 := u3x0 (d1688 v h) (neg2 b30) (neg2 b29)
  have b32 : ¬ v 32 := u4x3 h.g0.c192 (neg2 b3) (neg2 b8) (neg2 b29)
  have b53 : ¬ v 53 := u4x3 h.g1.c255 (neg2 b3) (neg2 b8) (neg2 b50)
  have b56 : v 56 := u4x3 h.g7.c1326 b53 b66 b55
  have b14 : ¬ v 14 := u4x1 h.g1.c258 (neg2 b3) (neg2 b50) (neg2 b56)
  have b35 : ¬ v 35 := u4x1 h.g2.c510 (neg2 b29) (neg2 b50) (neg2 b56)
  have b12 : v 12 := u4x2 h.g4.c714 b6 (neg2 b57) b14
  have b34 : v 34 := u4x2 h.g5.c1011 b32 (neg2 b69) b35
  exact u4x4 h.g0.c194 (neg2 b3) (neg2 b12) (neg2 b29) (neg2 b34)

theorem d1739 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 68 ∨ ¬ v 55 ∨ ¬ v 6 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b22 : v 22 := u3x2 h.g7.c1349 (neg2 b81) (neg2 b66)
  have b24 : ¬ v 24 := u4x3 h.g0.c170 (neg2 b3) (neg2 b6) (neg2 b22)
  have b27 : ¬ v 27 := u4x1 h.g2.c446 (neg2 b22) (neg2 b50) (neg2 b55)
  exact u4x4 h.g5.c902 b24 (neg2 b66) b27 (neg2 b68)

theorem d1740 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 11 ∨ ¬ v 8 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b58 : v 58 := u1x0 (d1451 v h) 
  have b5 : v 5 := u4x0 h.g3.c632 (neg2 b58) b11 (neg2 b62)
  have b7 : v 7 := u4x0 h.g3.c659 (neg2 b58) b11 (neg2 b62)
  exact u4x4 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d1741 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 66 ∨ ¬ v 35 ∨ ¬ v 55 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b57 : v 57 := u1x0 (d1452 v h) 
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b12 : ¬ v 12 := u4x1 h.g1.c257 (neg2 b3) (neg2 b50) (neg2 b55)
  have b14 : ¬ v 14 := u4x1 h.g0.c195 (neg2 b3) (neg2 b29) (neg2 b35)
  have b8 : v 8 := u4x0 h.g4.c741 (neg2 b57) b12 b14
  have b39 : ¬ v 39 := u4x3 h.g0.c213 (neg2 b3) (neg2 b8) (neg2 b36)
  have b42 : ¬ v 42 := u4x3 h.g2.c468 (neg2 b29) (neg2 b35) (neg2 b36)
  have b41 : ¬ v 41 := u4x1 h.g3.c551 (neg2 b36) (neg2 b50) (neg2 b55)
  exact u4x4 h.g6.c1110 b39 b66 b41 b42

theorem d1742 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 62 ∨ v 77 ∨ v 46 ∨ ¬ v 19 ∨ ¬ v 18 ∨ v 66 ∨ ¬ v 55 ∨ v 43 ∨ ¬ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b39 : ¬ v 39 := u4x2 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b40)
  have b42 : ¬ v 42 := u7x2 (d1653 v h) b43 (neg2 b40) b77 b46 b62 b66
  have b41 : ¬ v 41 := u4x1 h.g3.c565 (neg2 b40) (neg2 b54) (neg2 b55)
  exact u4x4 h.g6.c1110 b39 b66 b41 b42

theorem d1743 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 36 ∨ v 66 ∨ ¬ v 68 ∨ v 53 ∨ ¬ v 8 ∨ v 56 ∨ ¬ v 65 ∨ ¬ v 55 ∨ ¬ v 6 ∨ v 52 ∨ v 43 ∨ ¬ v 54 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b2 : v 2 := u1x0 (d1453 v h) 
  have b67 : v 67 := u4x2 h.g7.c1320 b53 b66 b56
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b48 : ¬ v 48 := u4x1 h.g3.c586 (neg2 b47) (neg2 b54) (neg2 b55)
  have b75 : ¬ v 75 := u3x1 h.g7.c1352 (neg2 b81) b43
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b64 : v 64 := u4x2 h.g7.c1293 b52 b63 b56
  have b79 : ¬ v 79 := u4x2 h.g7.c1296 b52 b63 b56
  have b18 : v 18 := u4x0 h.g4.c809 b66 (neg2 b64) (neg2 b65)
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b15 : ¬ v 15 := u4x2 h.g0.c150 (neg2 b3) (neg2 b8) (neg2 b18)
  have b22 : ¬ v 22 := u4x2 h.g0.c170 (neg2 b3) (neg2 b6) (neg2 b24)
  have b19 : v 19 := u4x1 h.g4.c773 b15 (neg2 b64) (neg2 b65)
  have b26 : v 26 := u4x1 h.g4.c854 b22 (neg2 b67) (neg2 b68)
  have b46 : ¬ v 46 := u4x2 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b47)
  have b45 : ¬ v 45 := u4x2 h.g2.c433 (neg2 b24) (neg2 b26) (neg2 b47)
  have b77 : ¬ v 77 := u4x3 h.g6.c1217 b46 b66 b48
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b91 : ¬ v 91 := u3x0 h.g8.c1435 (neg2 b76) b46
  have b88 : ¬ v 88 := u3x0 h.g7.c1410 (neg2 b76) b45
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b78 : v 78 := u3x0 h.g8.c1448 b79 b80
  have b51 : v 51 := u3x2 h.g7.c1378 (neg2 b84) (neg2 b78)
  have b72 : ¬ v 72 := u2x1 (d1616 v h) (neg2 b78)
  have b11 : ¬ v 11 := u4x1 h.g0.c136 (neg2 b2) (neg2 b51) (neg2 b55)
  have b62 : ¬ v 62 := u4x0 (d1740 v h) b11 (neg2 b8) (neg2 b6)
  have b40 : ¬ v 40 := u10x0 (d1742 v h) b62 b77 b46 (neg2 b19) (neg2 b18) b66 (neg2 b55) b43 (neg2 b54)
  have b73 : ¬ v 73 := u4x2 h.g5.c1042 b36 b40 b62
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b39 : v 39 := u3x2 h.g8.c1442 (neg2 b92) (neg2 b74)
  have b38 : v 38 := u3x2 h.g7.c1417 (neg2 b89) (neg2 b74)
  exact u4x4 h.g0.c222 (neg2 b6) (neg2 b8) (neg2 b38) (neg2 b39)

theorem d1744 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 6 ∨ v 52 ∨ ¬ v 54 ∨ ¬ v 47 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b57 : v 57 := u1x0 (d1452 v h) 
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b31 : ¬ v 31 := u4x3 h.g0.c191 (neg2 b3) (neg2 b6) (neg2 b29)
  have b43 : ¬ v 43 := u4x0 h.g3.c571 (neg2 b47) (neg2 b50) (neg2 b54)
  have b33 : ¬ v 33 := u4x1 h.g2.c508 (neg2 b29) (neg2 b50) (neg2 b54)
  have b12 : ¬ v 12 := u4x1 h.g1.c257 (neg2 b3) (neg2 b50) (neg2 b55)
  have b34 : ¬ v 34 := u4x1 h.g2.c509 (neg2 b29) (neg2 b50) (neg2 b55)
  have b65 : v 65 := u4x3 h.g5.c991 b31 b33 b34
  have b35 : v 35 := u4x3 h.g5.c993 b31 b33 b34
  have b14 : ¬ v 14 := u4x1 h.g0.c195 (neg2 b3) (neg2 b29) (neg2 b35)
  have b56 : ¬ v 56 := u4x3 h.g2.c510 (neg2 b29) (neg2 b35) (neg2 b50)
  have b8 : v 8 := u4x0 h.g4.c741 (neg2 b57) b12 b14
  have b32 : ¬ v 32 := u4x3 h.g0.c192 (neg2 b3) (neg2 b8) (neg2 b29)
  have b53 : ¬ v 53 := u4x3 h.g1.c255 (neg2 b3) (neg2 b8) (neg2 b50)
  have b68 : v 68 := u4x3 h.g5.c1018 b32 b33 b34
  have b66 : ¬ v 66 := u5x0 (d1739 v h) (neg2 b68) (neg2 b55) (neg2 b6) (neg2 b50)
  have b36 : ¬ v 36 := u6x0 (d1741 v h) b66 (neg2 b35) (neg2 b55) (neg2 b50) (neg2 b29)
  have b63 : v 63 := u14x0 (d1743 v h) b36 b66 (neg2 b68) b53 (neg2 b8) b56 (neg2 b65) (neg2 b55) (neg2 b6) b52 b43 (neg2 b54) (neg2 b47)
  have b15 : v 15 := u3x2 h.g7.c1348 (neg2 b81) (neg2 b63)
  have b21 : ¬ v 21 := u4x1 h.g1.c300 (neg2 b15) (neg2 b29) (neg2 b35)
  have b18 : ¬ v 18 := u4x3 h.g0.c150 (neg2 b3) (neg2 b8) (neg2 b15)
  have b20 : ¬ v 20 := u4x1 h.g1.c362 (neg2 b15) (neg2 b50) (neg2 b55)
  exact u4x4 h.g4.c813 b18 b66 b20 b21

theorem d1745 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 64 ∨ ¬ v 56 ∨ v 66 ∨ v 55 ∨ v 52 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b65 : ¬ v 65 := u4x3 h.g4.c809 b18 b66 (neg2 b64)
  have b21 : v 21 := u4x3 h.g4.c810 b18 b66 (neg2 b64)
  have b63 : v 63 := u4x1 h.g7.c1297 b52 b55 b65
  have b15 : ¬ v 15 := u4x0 h.g1.c363 (neg2 b21) (neg2 b50) (neg2 b56)
  exact u3x3 h.g7.c1348 (neg2 b81) (neg2 b63) b15

theorem d1746 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 36 ∨ ¬ v 8 ∨ ¬ v 6 ∨ v 52 ∨ ¬ v 54 ∨ ¬ v 47 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b72 : ¬ v 72 := u3x1 h.g7.c1351 (neg2 b81) b36
  have b53 : ¬ v 53 := u4x3 h.g1.c255 (neg2 b3) (neg2 b8) (neg2 b50)
  have b32 : ¬ v 32 := u4x3 h.g0.c192 (neg2 b3) (neg2 b8) (neg2 b29)
  have b55 : ¬ v 55 := u7x0 (d1744 v h) (neg2 b6) b52 (neg2 b54) (neg2 b47) (neg2 b50) (neg2 b29)
  have b31 : ¬ v 31 := u4x3 h.g0.c191 (neg2 b3) (neg2 b6) (neg2 b29)
  have b43 : ¬ v 43 := u4x0 h.g3.c571 (neg2 b47) (neg2 b50) (neg2 b54)
  have b75 : ¬ v 75 := u3x1 h.g7.c1352 (neg2 b81) b43
  have b33 : ¬ v 33 := u4x1 h.g2.c508 (neg2 b29) (neg2 b50) (neg2 b54)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b68 : v 68 := u4x3 h.g7.c1324 b53 b66 b55
  have b56 : v 56 := u4x3 h.g7.c1326 b53 b66 b55
  have b35 : ¬ v 35 := u4x1 h.g2.c510 (neg2 b29) (neg2 b50) (neg2 b56)
  have b49 : ¬ v 49 := u4x1 h.g3.c587 (neg2 b47) (neg2 b54) (neg2 b56)
  have b64 : v 64 := u4x2 h.g5.c987 b31 b33 b35
  have b67 : v 67 := u4x2 h.g5.c996 b32 b66 b35
  have b18 : v 18 := u7x0 (d1745 v h) (neg2 b64) (neg2 b56) b66 b55 b52 (neg2 b50)
  have b15 : ¬ v 15 := u4x2 h.g0.c150 (neg2 b3) (neg2 b8) (neg2 b18)
  have b63 : ¬ v 63 := u3x1 h.g7.c1348 (neg2 b81) b15
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b65 : v 65 := u4x3 h.g7.c1297 b52 b63 b55
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b19 : v 19 := u4x1 h.g4.c773 b15 (neg2 b64) (neg2 b65)
  have b22 : ¬ v 22 := u4x2 h.g0.c170 (neg2 b3) (neg2 b6) (neg2 b24)
  have b46 : ¬ v 46 := u4x2 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b47)
  have b26 : v 26 := u4x1 h.g4.c854 b22 (neg2 b67) (neg2 b68)
  have b48 : v 48 := u4x2 h.g6.c1218 b46 b66 b49
  have b76 : ¬ v 76 := u4x2 h.g6.c1215 b46 b66 b49
  have b45 : ¬ v 45 := u4x2 h.g2.c433 (neg2 b24) (neg2 b26) (neg2 b47)
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b89 : ¬ v 89 := u3x0 h.g7.c1418 (neg2 b77) b45
  have b92 : ¬ v 92 := u3x0 h.g8.c1443 (neg2 b77) b46
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b60 : ¬ v 60 := u5x0 (d1724 v h) (neg2 b8) (neg2 b88) (neg2 b6) (neg2 b91)
  have b73 : ¬ v 73 := u5x0 (d1729 v h) (neg2 b8) (neg2 b88) (neg2 b6) (neg2 b91)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b40 : v 40 := u4x1 h.g5.c1040 b36 b60 (neg2 b74)
  have b39 : ¬ v 39 := u4x2 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b40)
  have b42 : ¬ v 42 := u4x1 h.g3.c566 (neg2 b40) (neg2 b54) (neg2 b56)
  have b41 : ¬ v 41 := u4x1 h.g3.c544 (neg2 b40) (neg2 b47) (neg2 b48)
  exact u4x4 h.g6.c1110 b39 b66 b41 b42

theorem d1747 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 24 ∨ ¬ v 66 ∨ v 32 ∨ v 33 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b22 : v 22 := u3x2 h.g7.c1349 (neg2 b81) (neg2 b66)
  have b35 : ¬ v 35 := u4x1 h.g2.c510 (neg2 b29) (neg2 b50) (neg2 b56)
  have b28 : ¬ v 28 := u4x1 h.g2.c447 (neg2 b22) (neg2 b50) (neg2 b56)
  have b67 : v 67 := u4x2 h.g5.c1014 b32 b33 b35
  exact u4x4 h.g5.c900 b24 (neg2 b66) (neg2 b67) b28

theorem d1748 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 32 ∨ v 55 ∨ ¬ v 6 ∨ v 52 ∨ v 33 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b22 : v 22 := u3x2 h.g7.c1349 (neg2 b81) (neg2 b66)
  have b24 : ¬ v 24 := u4x3 h.g0.c170 (neg2 b3) (neg2 b6) (neg2 b22)
  have b56 : ¬ v 56 := u7x0 (d1747 v h) b24 (neg2 b66) b32 b33 (neg2 b50) (neg2 b29)
  have b63 : v 63 := u4x1 h.g7.c1299 b52 b55 b56
  have b15 : v 15 := u3x2 h.g7.c1348 (neg2 b81) (neg2 b63)
  have b16 : v 16 := u3x2 h.g7.c1373 (neg2 b84) (neg2 b63)
  exact u3x3 (d1607 v h) (neg2 b66) (neg2 b15) (neg2 b16)

theorem d1749 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 6 ∨ v 52 ∨ ¬ v 54 ∨ ¬ v 47 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b55 : ¬ v 55 := u7x0 (d1744 v h) (neg2 b6) b52 (neg2 b54) (neg2 b47) (neg2 b50) (neg2 b29)
  have b33 : ¬ v 33 := u4x1 h.g2.c508 (neg2 b29) (neg2 b50) (neg2 b54)
  have b32 : ¬ v 32 := u4x3 h.g0.c192 (neg2 b3) (neg2 b8) (neg2 b29)
  have b53 : ¬ v 53 := u4x3 h.g1.c255 (neg2 b3) (neg2 b8) (neg2 b50)
  have b66 : ¬ v 66 := u8x0 (d1748 v h) b32 b55 (neg2 b6) b52 b33 (neg2 b50) (neg2 b29)
  have b56 : v 56 := u4x3 h.g7.c1326 b53 b66 b55
  have b36 : v 36 := u9x1 (d1746 v h) b66 (neg2 b8) (neg2 b6) b52 (neg2 b54) (neg2 b47) (neg2 b50) (neg2 b29)
  have b35 : ¬ v 35 := u4x1 h.g2.c510 (neg2 b29) (neg2 b50) (neg2 b56)
  have b39 : ¬ v 39 := u4x3 h.g0.c213 (neg2 b3) (neg2 b8) (neg2 b36)
  have b42 : ¬ v 42 := u4x1 h.g3.c552 (neg2 b36) (neg2 b50) (neg2 b56)
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  have b41 : v 41 := u4x2 h.g6.c1110 b39 b66 b42
  exact u4x4 h.g2.c467 (neg2 b29) (neg2 b34) (neg2 b36) (neg2 b41)

theorem d1750 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 8 ∨ v 31 ∨ v 33 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b57 : v 57 := u1x0 (d1452 v h) 
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b14 : ¬ v 14 := u4x1 h.g1.c258 (neg2 b3) (neg2 b50) (neg2 b56)
  have b35 : ¬ v 35 := u4x1 h.g2.c510 (neg2 b29) (neg2 b50) (neg2 b56)
  have b12 : v 12 := u4x2 h.g4.c741 b8 (neg2 b57) b14
  have b34 : v 34 := u4x2 h.g5.c993 b31 b33 b35
  exact u4x4 h.g0.c194 (neg2 b3) (neg2 b12) (neg2 b29) (neg2 b34)

theorem d1751 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 18 ∨ v 32 ∨ v 69 ∨ v 90 ∨ v 31 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : ¬ v 70 := u4x2 h.g5.c990 b31 b33 b35
  have b64 : v 64 := u4x2 h.g5.c987 b31 b33 b35
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b91 : ¬ v 91 := u3x0 h.g8.c1432 (neg2 b64) b18
  have b92 : ¬ v 92 := u3x0 h.g8.c1441 (neg2 b71) b32
  exact u3x3 h.g7.c1420 b90 b91 b92

theorem d1752 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 69 ∨ ¬ v 15 ∨ v 8 ∨ v 55 ∨ v 31 ∨ v 33 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b57 : v 57 := u1x0 (d1452 v h) 
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b56 : ¬ v 56 := u6x0 (d1750 v h) b8 b31 b33 (neg2 b50) (neg2 b29)
  have b90 : ¬ v 90 := u3x0 h.g7.c1423 (neg2 b57) b8
  have b53 : v 53 := u4x0 h.g7.c1326 b66 b55 b56
  have b32 : ¬ v 32 := u4x1 h.g2.c507 (neg2 b29) (neg2 b50) (neg2 b53)
  have b18 : ¬ v 18 := u4x1 h.g1.c360 (neg2 b15) (neg2 b50) (neg2 b53)
  have b35 : v 35 := u7x0 (d1751 v h) b18 b32 b69 b90 b31 b33
  have b14 : ¬ v 14 := u4x1 h.g0.c195 (neg2 b3) (neg2 b29) (neg2 b35)
  have b21 : ¬ v 21 := u4x1 h.g1.c300 (neg2 b15) (neg2 b29) (neg2 b35)
  have b12 : v 12 := u4x2 h.g4.c741 b8 (neg2 b57) b14
  have b20 : v 20 := u4x2 h.g4.c813 b18 b66 b21
  exact u4x4 h.g0.c152 (neg2 b3) (neg2 b12) (neg2 b15) (neg2 b20)

theorem d1753 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 52 ∨ ¬ v 54 ∨ ¬ v 47 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : v 3 := u1x0 (d1454 v h) 
  have b81 : v 81 := u1x0 h.g8.c1449 
  have b84 : v 84 := u1x0 h.g8.c1450 
  have b33 : ¬ v 33 := u4x1 h.g2.c508 (neg2 b29) (neg2 b50) (neg2 b54)
  have b31 : ¬ v 31 := u4x3 h.g0.c191 (neg2 b3) (neg2 b6) (neg2 b29)
  have b55 : ¬ v 55 := u7x0 (d1744 v h) (neg2 b6) b52 (neg2 b54) (neg2 b47) (neg2 b50) (neg2 b29)
  have b8 : ¬ v 8 := u7x0 (d1749 v h) (neg2 b6) b52 (neg2 b54) (neg2 b47) (neg2 b50) (neg2 b29)
  have b56 : ¬ v 56 := u6x0 (d1750 v h) b8 b31 b33 (neg2 b50) (neg2 b29)
  have b63 : v 63 := u4x1 h.g7.c1299 b52 b55 b56
  have b15 : v 15 := u3x2 h.g7.c1348 (neg2 b81) (neg2 b63)
  have b16 : v 16 := u3x2 h.g7.c1373 (neg2 b84) (neg2 b63)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b66 : v 66 := u9x0 (d1752 v h) b69 (neg2 b15) b8 b55 b31 b33 (neg2 b50) (neg2 b29)
  exact u3x3 (d1607 v h) (neg2 b66) (neg2 b15) (neg2 b16)

theorem d1767 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 16 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : v 2 := u1x0 (d1453 v h) 
  exact u4x4 h.g0.c29 (neg2 b2) (neg2 b7) (neg2 b16) (neg2 b18)

theorem d1769 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 11 ∨ ¬ v 16 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : v 2 := u1x0 (d1453 v h) 
  exact u4x4 h.g0.c31 (neg2 b2) (neg2 b11) (neg2 b16) (neg2 b20)

theorem d1770 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 21 ∨ ¬ v 16 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : v 2 := u1x0 (d1453 v h) 
  exact u4x4 h.g0.c32 (neg2 b2) (neg2 b13) (neg2 b16) (neg2 b21)

theorem d1772 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 5 ∨ ¬ v 24 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : v 2 := u1x0 (d1453 v h) 
  exact u4x4 h.g0.c49 (neg2 b2) (neg2 b5) (neg2 b23) (neg2 b24)

theorem d1775 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 11 ∨ ¬ v 23 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : v 2 := u1x0 (d1453 v h) 
  exact u4x4 h.g0.c52 (neg2 b2) (neg2 b11) (neg2 b23) (neg2 b27)

theorem d1776 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 13 ∨ ¬ v 23 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : v 2 := u1x0 (d1453 v h) 
  exact u4x4 h.g0.c53 (neg2 b2) (neg2 b13) (neg2 b23) (neg2 b28)

theorem d1778 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 5 ∨ ¬ v 30 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : v 2 := u1x0 (d1453 v h) 
  exact u4x4 h.g0.c70 (neg2 b2) (neg2 b5) (neg2 b30) (neg2 b31)

theorem d1779 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 32 ∨ ¬ v 30 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : v 2 := u1x0 (d1453 v h) 
  exact u4x4 h.g0.c71 (neg2 b2) (neg2 b7) (neg2 b30) (neg2 b32)

theorem d1781 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 30 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : v 2 := u1x0 (d1453 v h) 
  exact u4x4 h.g0.c73 (neg2 b2) (neg2 b11) (neg2 b30) (neg2 b34)

theorem d1782 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 30 ∨ ¬ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : v 2 := u1x0 (d1453 v h) 
  exact u4x4 h.g0.c74 (neg2 b2) (neg2 b13) (neg2 b30) (neg2 b35)

theorem d1784 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 38 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : v 2 := u1x0 (d1453 v h) 
  exact u4x4 h.g0.c91 (neg2 b2) (neg2 b5) (neg2 b37) (neg2 b38)

theorem d1785 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 39 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : v 2 := u1x0 (d1453 v h) 
  exact u4x4 h.g0.c92 (neg2 b2) (neg2 b7) (neg2 b37) (neg2 b39)

theorem d1787 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 11 ∨ ¬ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : v 2 := u1x0 (d1453 v h) 
  exact u4x4 h.g0.c94 (neg2 b2) (neg2 b11) (neg2 b37) (neg2 b41)

theorem d1788 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 42 ∨ ¬ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : v 2 := u1x0 (d1453 v h) 
  exact u4x4 h.g0.c95 (neg2 b2) (neg2 b13) (neg2 b37) (neg2 b42)

theorem d1790 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 5 ∨ ¬ v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : v 2 := u1x0 (d1453 v h) 
  exact u4x4 h.g0.c112 (neg2 b2) (neg2 b5) (neg2 b44) (neg2 b45)

theorem d1791 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 7 ∨ ¬ v 46 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : v 2 := u1x0 (d1453 v h) 
  exact u4x4 h.g0.c113 (neg2 b2) (neg2 b7) (neg2 b44) (neg2 b46)

theorem d1793 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 11 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : v 2 := u1x0 (d1453 v h) 
  exact u4x4 h.g0.c115 (neg2 b2) (neg2 b11) (neg2 b44) (neg2 b48)

theorem d1794 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 13 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : v 2 := u1x0 (d1453 v h) 
  exact u4x4 h.g0.c116 (neg2 b2) (neg2 b13) (neg2 b44) (neg2 b49)

theorem d1796 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 52 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : v 2 := u1x0 (d1453 v h) 
  exact u4x4 h.g0.c133 (neg2 b2) (neg2 b5) (neg2 b51) (neg2 b52)

theorem d1797 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 7 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : v 2 := u1x0 (d1453 v h) 
  exact u4x4 h.g0.c134 (neg2 b2) (neg2 b7) (neg2 b51) (neg2 b53)

theorem d1799 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 11 ∨ ¬ v 55 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : v 2 := u1x0 (d1453 v h) 
  exact u4x4 h.g0.c136 (neg2 b2) (neg2 b11) (neg2 b51) (neg2 b55)

theorem d1800 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 51 ∨ ¬ v 56 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : v 2 := u1x0 (d1453 v h) 
  exact u4x4 h.g0.c137 (neg2 b2) (neg2 b13) (neg2 b51) (neg2 b56)

theorem d1803 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u1x0 (d1454 v h) 
  exact u4x4 h.g0.c150 (neg2 b3) (neg2 b8) (neg2 b15) (neg2 b18)

theorem d1805 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 12 ∨ ¬ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u1x0 (d1454 v h) 
  exact u4x4 h.g0.c152 (neg2 b3) (neg2 b12) (neg2 b15) (neg2 b20)

theorem d1806 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 14 ∨ ¬ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u1x0 (d1454 v h) 
  exact u4x4 h.g0.c153 (neg2 b3) (neg2 b14) (neg2 b15) (neg2 b21)

theorem d1808 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u1x0 (d1454 v h) 
  exact u4x4 h.g0.c170 (neg2 b3) (neg2 b6) (neg2 b22) (neg2 b24)

theorem d1811 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 22 ∨ ¬ v 12 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u1x0 (d1454 v h) 
  exact u4x4 h.g0.c173 (neg2 b3) (neg2 b12) (neg2 b22) (neg2 b27)

theorem d1812 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 14 ∨ ¬ v 22 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u1x0 (d1454 v h) 
  exact u4x4 h.g0.c174 (neg2 b3) (neg2 b14) (neg2 b22) (neg2 b28)

theorem d1814 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 6 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u1x0 (d1454 v h) 
  exact u4x4 h.g0.c191 (neg2 b3) (neg2 b6) (neg2 b29) (neg2 b31)

theorem d1815 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 32 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u1x0 (d1454 v h) 
  exact u4x4 h.g0.c192 (neg2 b3) (neg2 b8) (neg2 b29) (neg2 b32)

theorem d1816 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 33 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u1x0 (d1454 v h) 
  exact u4x4 h.g0.c193 (neg2 b3) (neg2 b10) (neg2 b29) (neg2 b33)

theorem d1817 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 12 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u1x0 (d1454 v h) 
  exact u4x4 h.g0.c194 (neg2 b3) (neg2 b12) (neg2 b29) (neg2 b34)

theorem d1818 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 35 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u1x0 (d1454 v h) 
  exact u4x4 h.g0.c195 (neg2 b3) (neg2 b14) (neg2 b29) (neg2 b35)

theorem d1820 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 36 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u1x0 (d1454 v h) 
  exact u4x4 h.g0.c212 (neg2 b3) (neg2 b6) (neg2 b36) (neg2 b38)

theorem d1821 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 39 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u1x0 (d1454 v h) 
  exact u4x4 h.g0.c213 (neg2 b3) (neg2 b8) (neg2 b36) (neg2 b39)

theorem d1823 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 12 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u1x0 (d1454 v h) 
  exact u4x4 h.g0.c215 (neg2 b3) (neg2 b12) (neg2 b36) (neg2 b41)

theorem d1824 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 42 ∨ ¬ v 14 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u1x0 (d1454 v h) 
  exact u4x4 h.g0.c216 (neg2 b3) (neg2 b14) (neg2 b36) (neg2 b42)

theorem d1826 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 43 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u1x0 (d1454 v h) 
  exact u4x4 h.g1.c233 (neg2 b3) (neg2 b6) (neg2 b43) (neg2 b45)

theorem d1827 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 46 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u1x0 (d1454 v h) 
  exact u4x4 h.g1.c234 (neg2 b3) (neg2 b8) (neg2 b43) (neg2 b46)

theorem d1828 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 43 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u1x0 (d1454 v h) 
  exact u4x4 h.g1.c235 (neg2 b3) (neg2 b10) (neg2 b43) (neg2 b47)

theorem d1829 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 43 ∨ ¬ v 12 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u1x0 (d1454 v h) 
  exact u4x4 h.g1.c236 (neg2 b3) (neg2 b12) (neg2 b43) (neg2 b48)

theorem d1830 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 49 ∨ ¬ v 14 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u1x0 (d1454 v h) 
  exact u4x4 h.g1.c237 (neg2 b3) (neg2 b14) (neg2 b43) (neg2 b49)

theorem d1832 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 6 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u1x0 (d1454 v h) 
  exact u4x4 h.g1.c254 (neg2 b3) (neg2 b6) (neg2 b50) (neg2 b52)

theorem d1833 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 53 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u1x0 (d1454 v h) 
  exact u4x4 h.g1.c255 (neg2 b3) (neg2 b8) (neg2 b50) (neg2 b53)

theorem d1835 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 12 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u1x0 (d1454 v h) 
  exact u4x4 h.g1.c257 (neg2 b3) (neg2 b12) (neg2 b50) (neg2 b55)

theorem d1836 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 14 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u1x0 (d1454 v h) 
  exact u4x4 h.g1.c258 (neg2 b3) (neg2 b14) (neg2 b50) (neg2 b56)

theorem d1837 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 65 ∨ v 64 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr z))
  have b58 : v 58 := u1x0 (d1451 v h) 
  exact u4x4 h.g3.c625 b5 (neg2 b58) b64 b65

theorem d1838 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 62 ∨ v 64 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr z))
  have b58 : v 58 := u1x0 (d1451 v h) 
  exact u4x4 h.g3.c626 b5 (neg2 b58) b64 (neg2 b62)

theorem d1839 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 5 ∨ v 64 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr z))
  have b58 : v 58 := u1x0 (d1451 v h) 
  exact u4x4 h.g3.c627 b5 (neg2 b58) b64 b13

theorem d1840 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 60 ∨ v 65 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr z))
  have b58 : v 58 := u1x0 (d1451 v h) 
  exact u4x4 h.g3.c628 b5 (neg2 b58) (neg2 b60) b65

theorem d1841 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 62 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b58 : v 58 := u1x0 (d1451 v h) 
  exact u4x4 h.g3.c629 b5 (neg2 b58) (neg2 b60) (neg2 b62)

theorem d1842 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 13 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b58 : v 58 := u1x0 (d1451 v h) 
  exact u4x4 h.g3.c630 b5 (neg2 b58) (neg2 b60) b13

theorem d1843 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 11 ∨ v 65 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr z))
  have b58 : v 58 := u1x0 (d1451 v h) 
  exact u4x4 h.g3.c631 b5 (neg2 b58) b11 b65

theorem d1844 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 5 ∨ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr z))
  have b58 : v 58 := u1x0 (d1451 v h) 
  exact u4x4 h.g3.c632 b5 (neg2 b58) b11 (neg2 b62)

theorem d1845 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 11 ∨ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr z))
  have b58 : v 58 := u1x0 (d1451 v h) 
  exact u4x4 h.g3.c633 b5 (neg2 b58) b11 b13

theorem d1846 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 68 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b58 : v 58 := u1x0 (d1451 v h) 
  exact u4x4 h.g3.c652 b7 (neg2 b58) b67 b68

theorem d1847 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ ¬ v 62 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b58 : v 58 := u1x0 (d1451 v h) 
  exact u4x4 h.g3.c653 b7 (neg2 b58) b67 (neg2 b62)

theorem d1848 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 67 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b58 : v 58 := u1x0 (d1451 v h) 
  exact u4x4 h.g3.c654 b7 (neg2 b58) b67 b13

theorem d1849 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ v 68 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b58 : v 58 := u1x0 (d1451 v h) 
  exact u4x4 h.g3.c655 b7 (neg2 b58) (neg2 b60) b68

theorem d1850 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 62 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b58 : v 58 := u1x0 (d1451 v h) 
  exact u4x4 h.g3.c656 b7 (neg2 b58) (neg2 b60) (neg2 b62)

theorem d1851 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 7 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b58 : v 58 := u1x0 (d1451 v h) 
  exact u4x4 h.g3.c657 b7 (neg2 b58) (neg2 b60) b13

theorem d1852 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 11 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b58 : v 58 := u1x0 (d1451 v h) 
  exact u4x4 h.g3.c658 b7 (neg2 b58) b11 b68

theorem d1853 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 7 ∨ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr z))
  have b58 : v 58 := u1x0 (d1451 v h) 
  exact u4x4 h.g3.c659 b7 (neg2 b58) b11 (neg2 b62)

theorem d1854 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 11 ∨ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr z))
  have b58 : v 58 := u1x0 (d1451 v h) 
  exact u4x4 h.g3.c660 b7 (neg2 b58) b11 b13

theorem d1855 (v : Nat → Prop) (h : Inputs v) : v 65 ∨ v 64 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : ¬ v 65 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr z))
  have b57 : v 57 := u1x0 (d1452 v h) 
  exact u4x4 h.g4.c706 b6 (neg2 b57) b64 b65

theorem d1856 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 64 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr z))
  have b57 : v 57 := u1x0 (d1452 v h) 
  exact u4x4 h.g4.c707 b6 (neg2 b57) b64 (neg2 b61)

theorem d1857 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 64 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr z))
  have b57 : v 57 := u1x0 (d1452 v h) 
  exact u4x4 h.g4.c708 b6 (neg2 b57) b64 b14

theorem d1858 (v : Nat → Prop) (h : Inputs v) : v 65 ∨ ¬ v 59 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : ¬ v 65 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr z))
  have b57 : v 57 := u1x0 (d1452 v h) 
  exact u4x4 h.g4.c709 b6 (neg2 b57) (neg2 b59) b65

theorem d1859 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 59 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr z))
  have b57 : v 57 := u1x0 (d1452 v h) 
  exact u4x4 h.g4.c710 b6 (neg2 b57) (neg2 b59) (neg2 b61)

theorem d1860 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 59 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr z))
  have b57 : v 57 := u1x0 (d1452 v h) 
  exact u4x4 h.g4.c711 b6 (neg2 b57) (neg2 b59) b14

theorem d1861 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 65 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr z))
  have b57 : v 57 := u1x0 (d1452 v h) 
  exact u4x4 h.g4.c712 b6 (neg2 b57) b12 b65

theorem d1862 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 12 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr z))
  have b57 : v 57 := u1x0 (d1452 v h) 
  exact u4x4 h.g4.c713 b6 (neg2 b57) b12 (neg2 b61)

theorem d1863 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 12 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr z))
  have b57 : v 57 := u1x0 (d1452 v h) 
  exact u4x4 h.g4.c714 b6 (neg2 b57) b12 b14

theorem d1864 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 68 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr z))
  have b57 : v 57 := u1x0 (d1452 v h) 
  exact u4x4 h.g4.c733 b8 (neg2 b57) b67 b68

theorem d1865 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ ¬ v 61 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr z))
  have b57 : v 57 := u1x0 (d1452 v h) 
  exact u4x4 h.g4.c734 b8 (neg2 b57) b67 (neg2 b61)

theorem d1866 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 14 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr z))
  have b57 : v 57 := u1x0 (d1452 v h) 
  exact u4x4 h.g4.c735 b8 (neg2 b57) b67 b14

theorem d1867 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 68 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr z))
  have b57 : v 57 := u1x0 (d1452 v h) 
  exact u4x4 h.g4.c736 b8 (neg2 b57) (neg2 b59) b68

theorem d1868 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 61 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr z))
  have b57 : v 57 := u1x0 (d1452 v h) 
  exact u4x4 h.g4.c737 b8 (neg2 b57) (neg2 b59) (neg2 b61)

theorem d1869 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 14 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr z))
  have b57 : v 57 := u1x0 (d1452 v h) 
  exact u4x4 h.g4.c738 b8 (neg2 b57) (neg2 b59) b14

theorem d1870 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 12 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr z))
  have b57 : v 57 := u1x0 (d1452 v h) 
  exact u4x4 h.g4.c739 b8 (neg2 b57) b12 b68

theorem d1871 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 12 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr z))
  have b57 : v 57 := u1x0 (d1452 v h) 
  exact u4x4 h.g4.c740 b8 (neg2 b57) b12 (neg2 b61)

theorem d1872 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 12 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr z))
  have b57 : v 57 := u1x0 (d1452 v h) 
  exact u4x4 h.g4.c741 b8 (neg2 b57) b12 b14

theorem d1873 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr z)
  have b81 : v 81 := u1x0 h.g8.c1449 
  exact u3x3 h.g7.c1348 (neg2 b81) (neg2 b63) b15

theorem d1874 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 22 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr z)
  have b81 : v 81 := u1x0 h.g8.c1449 
  exact u3x3 h.g7.c1349 (neg2 b81) (neg2 b66) b22

theorem d1875 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr z)
  have b81 : v 81 := u1x0 h.g8.c1449 
  exact u3x3 h.g7.c1350 (neg2 b81) (neg2 b69) b29

theorem d1876 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr z)
  have b81 : v 81 := u1x0 h.g8.c1449 
  exact u3x3 h.g7.c1351 (neg2 b81) (neg2 b72) b36

theorem d1877 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr z)
  have b81 : v 81 := u1x0 h.g8.c1449 
  exact u3x3 h.g7.c1352 (neg2 b81) (neg2 b75) b43

theorem d1878 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr z)
  have b81 : v 81 := u1x0 h.g8.c1449 
  exact u3x3 h.g7.c1353 (neg2 b81) (neg2 b78) b50

theorem d1879 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 16 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr z)
  have b84 : v 84 := u1x0 h.g8.c1450 
  exact u3x3 h.g7.c1373 (neg2 b84) (neg2 b63) b16

theorem d1880 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 23 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr z)
  have b84 : v 84 := u1x0 h.g8.c1450 
  exact u3x3 h.g7.c1374 (neg2 b84) (neg2 b66) b23

theorem d1881 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 30 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr z)
  have b84 : v 84 := u1x0 h.g8.c1450 
  exact u3x3 h.g7.c1375 (neg2 b84) (neg2 b69) b30

theorem d1882 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr z)
  have b84 : v 84 := u1x0 h.g8.c1450 
  exact u3x3 h.g7.c1376 (neg2 b84) (neg2 b72) b37

theorem d1883 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr z)
  have b84 : v 84 := u1x0 h.g8.c1450 
  exact u3x3 h.g7.c1377 (neg2 b84) (neg2 b75) b44

theorem d1884 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr z)
  have b84 : v 84 := u1x0 h.g8.c1450 
  exact u3x3 h.g7.c1378 (neg2 b84) (neg2 b78) b51

theorem d1885 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr z)
  have b58 : v 58 := u1x0 (d1451 v h) 
  exact u3x3 h.g7.c1397 (neg2 b87) (neg2 b58) b5

theorem d1886 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr z)
  have b57 : v 57 := u1x0 (d1452 v h) 
  exact u3x3 h.g7.c1398 (neg2 b87) (neg2 b57) b6

theorem d1887 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr z)
  have b58 : v 58 := u1x0 (d1451 v h) 
  exact u3x3 h.g7.c1422 (neg2 b90) (neg2 b58) b7

theorem d1888 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr z)
  have b57 : v 57 := u1x0 (d1452 v h) 
  exact u3x3 h.g7.c1423 (neg2 b90) (neg2 b57) b8

theorem d1889 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 15 ∨ v 31 ∨ v 8 ∨ v 6 ∨ v 33 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b66 : ¬ v 66 := u3x0 (d1607 v h) (neg2 b15) (neg2 b16)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b30 : ¬ v 30 := u4x3 h.g1.c295 (neg2 b15) (neg2 b16) (neg2 b29)
  have b55 : v 55 := u9x4 (d1752 v h) b66 b69 (neg2 b15) b8 b31 b33 (neg2 b50) (neg2 b29)
  have b12 : ¬ v 12 := u3x1 (d1835 v h) (neg2 b55) (neg2 b50)
  have b34 : ¬ v 34 := u4x1 h.g2.c509 (neg2 b29) (neg2 b50) (neg2 b55)
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  exact u4x4 h.g5.c964 b30 b33 b34 b61

theorem d1890 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 31 ∨ v 8 ∨ v 6 ∨ v 52 ∨ ¬ v 54 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b33 : ¬ v 33 := u4x1 h.g2.c508 (neg2 b29) (neg2 b50) (neg2 b54)
  have b56 : ¬ v 56 := u6x0 (d1750 v h) b8 b31 b33 (neg2 b50) (neg2 b29)
  have b19 : ¬ v 19 := u4x1 h.g1.c361 (neg2 b15) (neg2 b50) (neg2 b54)
  have b16 : ¬ v 16 := u8x0 (d1889 v h) (neg2 b15) b31 b8 b6 b33 (neg2 b50) (neg2 b29)
  have b63 : ¬ v 63 := u2x0 (d1879 v h) b16
  have b55 : v 55 := u4x2 h.g7.c1299 b52 b63 b56
  have b64 : v 64 := u4x2 h.g7.c1293 b52 b63 b56
  have b12 : ¬ v 12 := u3x1 (d1835 v h) (neg2 b55) (neg2 b50)
  have b65 : ¬ v 65 := u4x3 h.g4.c800 b16 b19 (neg2 b64)
  exact u3x3 (d1861 v h) b12 b65 b6

theorem d1891 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 8 ∨ v 6 ∨ v 52 ∨ ¬ v 54 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b33 : ¬ v 33 := u4x1 h.g2.c508 (neg2 b29) (neg2 b50) (neg2 b54)
  have b56 : ¬ v 56 := u6x0 (d1750 v h) b8 b31 b33 (neg2 b50) (neg2 b29)
  have b15 : ¬ v 15 := u8x0 (d1890 v h) b31 b8 b6 b52 (neg2 b54) (neg2 b50) (neg2 b29)
  have b63 : ¬ v 63 := u2x0 (d1873 v h) b15
  have b55 : v 55 := u4x2 h.g7.c1299 b52 b63 b56
  have b12 : ¬ v 12 := u3x1 (d1835 v h) (neg2 b55) (neg2 b50)
  have b34 : ¬ v 34 := u4x1 h.g2.c509 (neg2 b29) (neg2 b50) (neg2 b55)
  have b14 : v 14 := u3x0 (d1863 v h) b12 b6
  have b35 : v 35 := u4x3 h.g5.c993 b31 b33 b34
  exact u3x3 (d1818 v h) (neg2 b14) (neg2 b35) (neg2 b29)

theorem d1892 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 15 ∨ v 8 ∨ v 52 ∨ ¬ v 54 ∨ ¬ v 47 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b63 : ¬ v 63 := u2x0 (d1873 v h) b15
  have b6 : ¬ v 6 := u6x0 (d1753 v h) b52 (neg2 b54) (neg2 b47) (neg2 b50) (neg2 b29)
  have b31 : v 31 := u7x0 (d1891 v h) b8 b6 b52 (neg2 b54) (neg2 b50) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b43 : ¬ v 43 := u4x0 h.g3.c571 (neg2 b47) (neg2 b50) (neg2 b54)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b33 : ¬ v 33 := u4x1 h.g2.c508 (neg2 b29) (neg2 b50) (neg2 b54)
  have b12 : ¬ v 12 := u3x1 (d1835 v h) (neg2 b55) (neg2 b50)
  have b34 : ¬ v 34 := u4x1 h.g2.c509 (neg2 b29) (neg2 b50) (neg2 b55)
  have b48 : ¬ v 48 := u4x1 h.g3.c586 (neg2 b47) (neg2 b54) (neg2 b55)
  have b65 : v 65 := u3x1 (d1861 v h) b12 b6
  have b14 : v 14 := u3x0 (d1863 v h) b12 b6
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  have b56 : ¬ v 56 := u3x0 (d1836 v h) (neg2 b14) (neg2 b50)
  have b64 : v 64 := u6x3 (d1694 v h) (neg2 b50) (neg2 b31) (neg2 b14) b63 (neg2 b29)
  have b30 : v 30 := u4x0 h.g5.c964 b33 b34 b61
  have b32 : v 32 := u4x0 h.g5.c1020 b33 b34 b35
  have b79 : ¬ v 79 := u4x2 h.g7.c1296 b52 b63 b56
  have b19 : v 19 := u4x1 h.g4.c773 b15 (neg2 b64) (neg2 b65)
  have b66 : ¬ v 66 := u3x0 (d1688 v h) (neg2 b30) (neg2 b29)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b53 : ¬ v 53 := u4x3 h.g2.c507 (neg2 b29) (neg2 b32) (neg2 b50)
  have b18 : v 18 := u4x0 h.g4.c809 b66 (neg2 b64) (neg2 b65)
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b46 : ¬ v 46 := u4x2 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b47)
  have b92 : ¬ v 92 := u3x0 h.g8.c1444 (neg2 b80) b53
  have b77 : ¬ v 77 := u4x3 h.g6.c1217 b46 b66 b48
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  exact u3x3 h.g8.c1435 (neg2 b91) (neg2 b76) b46

theorem d1893 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 8 ∨ v 52 ∨ ¬ v 54 ∨ ¬ v 47 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b6 : ¬ v 6 := u6x0 (d1753 v h) b52 (neg2 b54) (neg2 b47) (neg2 b50) (neg2 b29)
  have b33 : ¬ v 33 := u4x1 h.g2.c508 (neg2 b29) (neg2 b50) (neg2 b54)
  have b63 : ¬ v 63 := u2x0 (d1873 v h) b15
  have b55 : ¬ v 55 := u8x0 (d1892 v h) b15 b8 b52 (neg2 b54) (neg2 b47) (neg2 b50) (neg2 b29)
  have b56 : v 56 := u4x3 h.g7.c1299 b52 b63 b55
  have b65 : v 65 := u4x3 h.g7.c1297 b52 b63 b55
  have b80 : ¬ v 80 := u4x3 h.g7.c1298 b52 b63 b55
  have b14 : ¬ v 14 := u3x1 (d1836 v h) (neg2 b56) (neg2 b50)
  have b35 : ¬ v 35 := u4x1 h.g2.c510 (neg2 b29) (neg2 b50) (neg2 b56)
  have b49 : ¬ v 49 := u4x1 h.g3.c587 (neg2 b47) (neg2 b54) (neg2 b56)
  have b64 : v 64 := u3x1 (d1857 v h) b14 b6
  have b59 : ¬ v 59 := u4x2 h.g3.c702 b6 b63 b14
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b19 : v 19 := u4x1 h.g4.c773 b15 (neg2 b64) (neg2 b65)
  have b30 : v 30 := u4x0 h.g5.c960 b33 b59 b35
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g1.c377 (neg2 b19) (neg2 b54) (neg2 b56)
  have b66 : ¬ v 66 := u3x0 (d1688 v h) (neg2 b30) (neg2 b29)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b32 : v 32 := u4x0 h.g5.c1020 b33 b34 b35
  have b18 : v 18 := u4x0 h.g4.c810 b66 (neg2 b64) b21
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b53 : ¬ v 53 := u4x3 h.g2.c507 (neg2 b29) (neg2 b32) (neg2 b50)
  have b46 : ¬ v 46 := u4x2 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b47)
  have b91 : ¬ v 91 := u3x0 h.g8.c1436 (neg2 b79) b53
  have b92 : ¬ v 92 := u5x4 (d1587 v h) b46 b66 b49 (neg2 b12)
  exact u3x3 h.g7.c1420 b90 b91 b92

theorem d1894 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 12 ∨ v 19 ∨ ¬ v 15 ∨ v 33 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : ¬ v 20 := u3x0 (d1805 v h) (neg2 b12) (neg2 b15)
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b35 : ¬ v 35 := u4x1 h.g2.c510 (neg2 b29) (neg2 b50) (neg2 b56)
  have b21 : ¬ v 21 := u4x1 h.g1.c363 (neg2 b15) (neg2 b50) (neg2 b56)
  have b30 : v 30 := u4x0 h.g5.c966 b33 b34 b35
  have b16 : v 16 := u4x0 h.g4.c804 b19 b20 b21
  exact u4x4 h.g1.c295 (neg2 b15) (neg2 b16) (neg2 b29) (neg2 b30)

theorem d1895 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 55 ∨ v 19 ∨ ¬ v 15 ∨ v 6 ∨ v 52 ∨ v 33 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b56 : ¬ v 56 := u7x0 (d1894 v h) (neg2 b12) b19 (neg2 b15) b33 (neg2 b50) (neg2 b29)
  have b63 : v 63 := u4x1 h.g7.c1299 b52 b55 b56
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b66 : ¬ v 66 := u3x0 (d1607 v h) (neg2 b15) (neg2 b16)
  have b30 : ¬ v 30 := u4x3 h.g1.c295 (neg2 b15) (neg2 b16) (neg2 b29)
  have b53 : v 53 := u4x0 h.g7.c1326 b66 b55 b56
  have b61 : v 61 := u4x3 h.g5.c964 b30 b33 b34
  have b35 : v 35 := u4x3 h.g5.c966 b30 b33 b34
  have b18 : ¬ v 18 := u4x1 h.g1.c360 (neg2 b15) (neg2 b50) (neg2 b53)
  have b64 : v 64 := u3x1 (d1856 v h) (neg2 b61) b6
  have b21 : ¬ v 21 := u4x1 h.g1.c300 (neg2 b15) (neg2 b29) (neg2 b35)
  exact u4x4 h.g4.c810 b18 b66 (neg2 b64) b21

theorem d1896 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 19 ∨ ¬ v 29 ∨ ¬ v 15 ∨ v 6 ∨ v 52 ∨ v 33 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b12 : ¬ v 12 := u9x0 (d1895 v h) b55 b19 (neg2 b15) b6 b52 b33 (neg2 b50) (neg2 b29)
  have b65 : v 65 := u3x1 (d1861 v h) b12 b6
  have b14 : v 14 := u3x0 (d1863 v h) b12 b6
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  have b56 : ¬ v 56 := u3x0 (d1836 v h) (neg2 b14) (neg2 b50)
  have b63 : v 63 := u4x1 h.g7.c1299 b52 b55 b56
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b66 : ¬ v 66 := u3x0 (d1607 v h) (neg2 b15) (neg2 b16)
  have b30 : ¬ v 30 := u4x3 h.g1.c295 (neg2 b15) (neg2 b16) (neg2 b29)
  have b53 : v 53 := u4x0 h.g7.c1326 b66 b55 b56
  have b34 : v 34 := u4x2 h.g5.c964 b30 b33 b61
  have b18 : ¬ v 18 := u4x1 h.g1.c360 (neg2 b15) (neg2 b50) (neg2 b53)
  have b20 : ¬ v 20 := u4x1 h.g1.c299 (neg2 b15) (neg2 b29) (neg2 b34)
  exact u4x4 h.g4.c812 b18 b66 b20 (neg2 b65)

theorem d1897 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 15 ∨ ¬ v 29 ∨ ¬ v 50 ∨ v 6 ∨ v 52 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b55 : v 55 := u8x0 (d1896 v h) b19 (neg2 b29) (neg2 b15) b6 b52 b33 (neg2 b50)
  have b12 : ¬ v 12 := u3x1 (d1835 v h) (neg2 b55) (neg2 b50)
  have b34 : ¬ v 34 := u4x1 h.g2.c509 (neg2 b29) (neg2 b50) (neg2 b55)
  have b20 : ¬ v 20 := u4x1 h.g1.c362 (neg2 b15) (neg2 b50) (neg2 b55)
  have b65 : v 65 := u3x1 (d1861 v h) b12 b6
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  have b30 : v 30 := u4x0 h.g5.c964 b33 b34 b61
  have b16 : v 16 := u4x0 h.g4.c803 b19 b20 (neg2 b65)
  exact u4x4 h.g1.c295 (neg2 b15) (neg2 b16) (neg2 b29) (neg2 b30)

theorem d1898 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 6 ∨ v 52 ∨ ¬ v 54 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : ¬ v 33 := u4x1 h.g2.c508 (neg2 b29) (neg2 b50) (neg2 b54)
  have b19 : ¬ v 19 := u4x1 h.g1.c361 (neg2 b15) (neg2 b50) (neg2 b54)
  exact u7x7 (d1897 v h) b19 (neg2 b15) (neg2 b29) (neg2 b50) b6 b52 b33

theorem d1899 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 19 ∨ v 15 ∨ v 6 ∨ v 52 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b63 : ¬ v 63 := u2x0 (d1873 v h) b15
  have b65 : v 65 := u3x1 (d1861 v h) b12 b6
  have b14 : v 14 := u3x0 (d1863 v h) b12 b6
  have b64 : ¬ v 64 := u4x2 h.g4.c773 b15 b19 (neg2 b65)
  have b56 : ¬ v 56 := u3x0 (d1836 v h) (neg2 b14) (neg2 b50)
  exact u4x4 h.g7.c1293 b52 b63 b64 b56

theorem d1900 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 32 ∨ v 63 ∨ v 52 ∨ v 33 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b35 : v 35 := u4x3 h.g5.c1020 b32 b33 b34
  have b56 : v 56 := u4x3 h.g7.c1299 b52 b63 b55
  exact u4x4 h.g2.c510 (neg2 b29) (neg2 b35) (neg2 b50) (neg2 b56)

theorem d1901 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ ¬ v 54 ∨ ¬ v 47 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : ¬ v 33 := u4x1 h.g2.c508 (neg2 b29) (neg2 b50) (neg2 b54)
  have b6 : ¬ v 6 := u6x0 (d1753 v h) b52 (neg2 b54) (neg2 b47) (neg2 b50) (neg2 b29)
  have b15 : ¬ v 15 := u6x0 (d1898 v h) b6 b52 (neg2 b54) (neg2 b50) (neg2 b29)
  have b63 : ¬ v 63 := u2x0 (d1873 v h) b15
  have b8 : v 8 := u7x1 (d1893 v h) b15 b52 (neg2 b54) (neg2 b47) (neg2 b50) (neg2 b29)
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b12 : ¬ v 12 := u7x0 (d1900 v h) b32 b63 b52 b33 (neg2 b50) (neg2 b29)
  have b14 : v 14 := u3x0 (d1863 v h) b12 b6
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  have b56 : ¬ v 56 := u3x0 (d1836 v h) (neg2 b14) (neg2 b50)
  have b34 : v 34 := u4x2 h.g5.c1020 b32 b33 b35
  have b55 : v 55 := u4x2 h.g7.c1299 b52 b63 b56
  exact u4x4 h.g2.c509 (neg2 b29) (neg2 b34) (neg2 b50) (neg2 b55)

theorem d1902 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 14 ∨ v 31 ∨ v 6 ∨ v 33 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  have b34 : v 34 := u4x2 h.g5.c993 b31 b33 b35
  have b55 : ¬ v 55 := u4x3 h.g2.c509 (neg2 b29) (neg2 b34) (neg2 b50)
  have b70 : ¬ v 70 := u4x2 h.g5.c990 b31 b33 b35
  have b56 : ¬ v 56 := u3x0 (d1836 v h) (neg2 b14) (neg2 b50)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b69 : ¬ v 69 := u6x4 (d1733 v h) (neg2 b8) b6 b55 (neg2 b50) (neg2 b29)
  have b66 : v 66 := u4x1 h.g7.c1326 b53 b55 b56
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b30 : ¬ v 30 := u3x1 (d1688 v h) (neg2 b66) (neg2 b29)
  have b89 : ¬ v 89 := u3x0 h.g7.c1416 (neg2 b71) b31
  have b59 : v 59 := u4x2 h.g5.c959 b30 b33 (neg2 b71)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  exact u3x3 h.g7.c1406 (neg2 b88) (neg2 b59) b6

theorem d1903 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 70 ∨ v 61 ∨ v 31 ∨ v 6 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b59 : v 59 := u4x2 h.g5.c958 b30 b33 b61
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b88 : ¬ v 88 := u3x0 h.g7.c1406 (neg2 b59) b6
  have b89 : ¬ v 89 := u3x0 h.g7.c1416 (neg2 b71) b31
  exact u3x3 h.g7.c1395 b87 b88 b89

theorem d1904 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 15 ∨ v 31 ∨ v 6 ∨ ¬ v 54 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b33 : ¬ v 33 := u4x1 h.g2.c508 (neg2 b29) (neg2 b50) (neg2 b54)
  have b65 : v 65 := u3x1 (d1861 v h) b12 b6
  have b14 : v 14 := u3x0 (d1863 v h) b12 b6
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  have b56 : ¬ v 56 := u3x0 (d1836 v h) (neg2 b14) (neg2 b50)
  have b64 : v 64 := u4x2 h.g5.c987 b31 b33 b35
  have b34 : v 34 := u4x2 h.g5.c993 b31 b33 b35
  have b70 : ¬ v 70 := u4x2 h.g5.c990 b31 b33 b35
  have b19 : v 19 := u4x1 h.g4.c773 b15 (neg2 b64) (neg2 b65)
  have b55 : ¬ v 55 := u4x3 h.g2.c509 (neg2 b29) (neg2 b34) (neg2 b50)
  have b30 : v 30 := u6x0 (d1903 v h) b70 b61 b31 b6 b33
  have b66 : ¬ v 66 := u3x0 (d1688 v h) (neg2 b30) (neg2 b29)
  have b53 : v 53 := u4x0 h.g7.c1326 b66 b55 b56
  have b18 : v 18 := u4x0 h.g4.c809 b66 (neg2 b64) (neg2 b65)
  exact u4x4 h.g1.c373 (neg2 b18) (neg2 b19) (neg2 b53) (neg2 b54)

theorem d1905 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 19 ∨ ¬ v 64 ∨ v 56 ∨ ¬ v 65 ∨ v 55 ∨ ¬ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b53 : v 53 := u4x0 h.g7.c1326 b66 b55 b56
  have b18 : v 18 := u4x0 h.g4.c809 b66 (neg2 b64) (neg2 b65)
  exact u4x4 h.g1.c373 (neg2 b18) (neg2 b19) (neg2 b53) (neg2 b54)

theorem d1906 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 52 ∨ ¬ v 54 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : ¬ v 31 := u4x1 h.g2.c506 (neg2 b29) (neg2 b50) (neg2 b52)
  have b6 : ¬ v 6 := u3x1 (d1832 v h) (neg2 b52) (neg2 b50)
  have b33 : ¬ v 33 := u4x1 h.g2.c508 (neg2 b29) (neg2 b50) (neg2 b54)
  have b12 : v 12 := u7x0 (d1904 v h) b15 b31 b6 (neg2 b54) (neg2 b50) (neg2 b29)
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b35 : v 35 := u4x3 h.g5.c993 b31 b33 b34
  have b65 : v 65 := u4x3 h.g5.c991 b31 b33 b34
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b56 : ¬ v 56 := u4x3 h.g2.c510 (neg2 b29) (neg2 b35) (neg2 b50)
  have b64 : v 64 := u3x1 (d1857 v h) b14 b6
  have b19 : v 19 := u4x1 h.g4.c773 b15 (neg2 b64) (neg2 b65)
  have b66 : v 66 := u7x0 (d1905 v h) (neg2 b19) (neg2 b64) b56 (neg2 b65) b55 (neg2 b54)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b24 : ¬ v 24 := u4x1 h.g2.c443 (neg2 b22) (neg2 b50) (neg2 b52)
  have b28 : ¬ v 28 := u4x1 h.g1.c384 (neg2 b22) (neg2 b29) (neg2 b35)
  have b27 : ¬ v 27 := u3x0 (d1811 v h) (neg2 b22) (neg2 b12)
  exact u4x4 h.g5.c903 b24 (neg2 b66) b27 b28

theorem d1907 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 19 ∨ ¬ v 15 ∨ v 31 ∨ v 6 ∨ v 33 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b20 : ¬ v 20 := u3x0 (d1805 v h) (neg2 b12) (neg2 b15)
  have b65 : v 65 := u4x3 h.g5.c991 b31 b33 b34
  have b16 : v 16 := u4x0 h.g4.c803 b19 b20 (neg2 b65)
  have b18 : v 18 := u4x0 h.g4.c830 b19 b20 (neg2 b65)
  have b8 : v 8 := u8x3 (d1889 v h) (neg2 b16) (neg2 b15) b31 b6 b33 (neg2 b50) (neg2 b29)
  exact u3x3 (d1803 v h) (neg2 b15) (neg2 b18) (neg2 b8)

theorem d1908 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 15 ∨ ¬ v 29 ∨ v 31 ∨ v 6 ∨ v 33 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b12 : ¬ v 12 := u8x0 (d1907 v h) b19 (neg2 b15) b31 b6 b33 (neg2 b50) (neg2 b29)
  have b14 : v 14 := u3x0 (d1863 v h) b12 b6
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  have b21 : ¬ v 21 := u3x0 (d1806 v h) (neg2 b14) (neg2 b15)
  have b8 : ¬ v 8 := u7x0 (d1902 v h) (neg2 b14) b31 b6 b33 (neg2 b50) (neg2 b29)
  have b64 : v 64 := u4x2 h.g5.c987 b31 b33 b35
  have b16 : v 16 := u4x0 h.g4.c801 b19 (neg2 b64) b21
  exact u8x8 (d1889 v h) (neg2 b16) (neg2 b15) b31 b8 b6 b33 (neg2 b50) (neg2 b29)

theorem d1909 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 47 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b33 : ¬ v 33 := u4x1 h.g2.c508 (neg2 b29) (neg2 b50) (neg2 b54)
  have b52 : v 52 := u5x0 (d1901 v h) (neg2 b54) (neg2 b47) (neg2 b50) (neg2 b29)
  have b6 : ¬ v 6 := u3x1 (d1832 v h) (neg2 b52) (neg2 b50)
  have b31 : ¬ v 31 := u4x1 h.g2.c506 (neg2 b29) (neg2 b50) (neg2 b52)
  have b15 : v 15 := u5x0 (d1906 v h) (neg2 b52) (neg2 b54) (neg2 b50) (neg2 b29)
  have b19 : ¬ v 19 := u4x1 h.g1.c361 (neg2 b15) (neg2 b50) (neg2 b54)
  exact u7x7 (d1908 v h) b19 (neg2 b15) (neg2 b29) b31 b6 b33 (neg2 b50)

theorem d1910 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 31 ∨ v 33 ∨ v 6 ∨ v 54 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b14 : v 14 := u3x0 (d1863 v h) b12 b6
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  have b56 : ¬ v 56 := u3x0 (d1836 v h) (neg2 b14) (neg2 b50)
  have b34 : v 34 := u4x2 h.g5.c993 b31 b33 b35
  have b70 : ¬ v 70 := u4x2 h.g5.c990 b31 b33 b35
  have b55 : ¬ v 55 := u4x3 h.g2.c509 (neg2 b29) (neg2 b34) (neg2 b50)
  have b30 : v 30 := u6x0 (d1903 v h) b70 b61 b31 b6 b33
  have b51 : v 51 := u4x0 h.g7.c1290 b54 b55 b56
  exact u4x4 h.g2.c505 (neg2 b29) (neg2 b30) (neg2 b50) (neg2 b51)

theorem d1911 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 90 ∨ ¬ v 64 ∨ ¬ v 65 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b91 : ¬ v 91 := u3x0 h.g8.c1432 (neg2 b64) b18
  have b92 : ¬ v 92 := u3x0 h.g8.c1440 (neg2 b65) b18
  exact u3x3 h.g7.c1420 b90 b91 b92

theorem d1912 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 33 ∨ v 6 ∨ v 54 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b12 : v 12 := u7x0 (d1910 v h) b31 b33 b6 b54 (neg2 b50) (neg2 b29)
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b35 : v 35 := u4x3 h.g5.c993 b31 b33 b34
  have b71 : ¬ v 71 := u4x3 h.g5.c992 b31 b33 b34
  have b56 : ¬ v 56 := u4x3 h.g2.c510 (neg2 b29) (neg2 b35) (neg2 b50)
  have b51 : v 51 := u4x0 h.g7.c1290 b54 b55 b56
  have b30 : ¬ v 30 := u4x1 h.g2.c505 (neg2 b29) (neg2 b50) (neg2 b51)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b61 : v 61 := u4x3 h.g5.c964 b30 b33 b34
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b89 : ¬ v 89 := u3x0 h.g7.c1414 (neg2 b61) b6
  have b88 : ¬ v 88 := u3x0 h.g7.c1408 (neg2 b70) b31
  exact u3x3 h.g7.c1395 b87 b88 b89

theorem d1913 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 34 ∨ v 33 ∨ v 6 ∨ v 54 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b31 : v 31 := u6x0 (d1912 v h) b33 b6 b54 (neg2 b50) (neg2 b29)
  have b52 : ¬ v 52 := u4x3 h.g2.c506 (neg2 b29) (neg2 b31) (neg2 b50)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b56 : v 56 := u4x3 h.g7.c1317 b52 b54 b55
  have b80 : ¬ v 80 := u4x3 h.g7.c1316 b52 b54 b55
  have b14 : ¬ v 14 := u3x1 (d1836 v h) (neg2 b56) (neg2 b50)
  have b35 : ¬ v 35 := u4x1 h.g2.c510 (neg2 b29) (neg2 b50) (neg2 b56)
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  have b30 : v 30 := u4x0 h.g5.c966 b33 b34 b35
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b51 : ¬ v 51 := u4x3 h.g2.c505 (neg2 b29) (neg2 b30) (neg2 b50)
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b61 : v 61 := u4x3 h.g6.c1282 b51 b54 b59
  have b88 : ¬ v 88 := u3x0 h.g7.c1411 (neg2 b79) b52
  have b89 : ¬ v 89 := u3x0 h.g7.c1414 (neg2 b61) b6
  exact u3x3 h.g7.c1395 b87 b88 b89

theorem d1914 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 33 ∨ v 6 ∨ v 54 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b31 : v 31 := u6x0 (d1912 v h) b33 b6 b54 (neg2 b50) (neg2 b29)
  have b52 : ¬ v 52 := u4x3 h.g2.c506 (neg2 b29) (neg2 b31) (neg2 b50)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b55 : v 55 := u7x0 (d1913 v h) b34 b33 b6 b54 (neg2 b50) (neg2 b29)
  have b12 : ¬ v 12 := u3x1 (d1835 v h) (neg2 b55) (neg2 b50)
  have b14 : v 14 := u3x0 (d1863 v h) b12 b6
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  have b56 : ¬ v 56 := u3x0 (d1836 v h) (neg2 b14) (neg2 b50)
  have b30 : v 30 := u4x0 h.g5.c964 b33 b34 b61
  have b79 : ¬ v 79 := u4x2 h.g7.c1314 b52 b54 b56
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b51 : ¬ v 51 := u4x3 h.g2.c505 (neg2 b29) (neg2 b30) (neg2 b50)
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b59 : v 59 := u4x2 h.g6.c1282 b51 b54 b61
  have b89 : ¬ v 89 := u3x0 h.g7.c1419 (neg2 b80) b52
  have b88 : ¬ v 88 := u3x0 h.g7.c1406 (neg2 b59) b6
  exact u3x3 h.g7.c1395 b87 b88 b89

theorem d1915 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 6 ∨ ¬ v 29 ∨ v 54 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : v 31 := u6x0 (d1912 v h) b33 b6 b54 (neg2 b50) (neg2 b29)
  have b52 : ¬ v 52 := u4x3 h.g2.c506 (neg2 b29) (neg2 b31) (neg2 b50)
  have b34 : v 34 := u6x0 (d1914 v h) b33 b6 b54 (neg2 b50) (neg2 b29)
  have b12 : ¬ v 12 := u3x1 (d1817 v h) (neg2 b34) (neg2 b29)
  have b55 : ¬ v 55 := u4x3 h.g2.c509 (neg2 b29) (neg2 b34) (neg2 b50)
  have b14 : v 14 := u3x0 (d1863 v h) b12 b6
  have b56 : v 56 := u4x3 h.g7.c1317 b52 b54 b55
  exact u3x3 (d1836 v h) (neg2 b56) (neg2 b14) (neg2 b50)

end Cached8101.ThreeBackup
