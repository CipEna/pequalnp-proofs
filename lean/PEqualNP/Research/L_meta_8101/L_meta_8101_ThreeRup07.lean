import PEqualNP.Research.L_meta_8101.L_meta_8101_ThreeRup06

namespace Cached8101.ThreeBackup

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d3914 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 65 ∨ ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 35 ∨ ¬ v 88 ∨ v 66 ∨ v 61 ∨ ¬ v 47 ∨ ¬ v 7 ∨ ¬ v 45 ∨ v 49 ∨ v 63 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b12 : v 12 := u3x0 (d1861 v h) b65 b6
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b24 : ¬ v 24 := u7x1 (d2116 v h) (neg2 b30) b59 b49 (neg2 b45) b61 (neg2 b31)
  have b67 : ¬ v 67 := u4x2 h.g4.c890 b24 b63 (neg2 b68)
  have b27 : v 27 := u4x2 h.g4.c893 b24 b63 (neg2 b68)
  have b22 : ¬ v 22 := u3x1 (d1811 v h) (neg2 b27) (neg2 b12)
  have b26 : v 26 := u4x1 h.g4.c851 b22 b60 (neg2 b68)
  have b54 : ¬ v 54 := u7x0 (d3913 v h) (neg2 b26) (neg2 b27) b65 (neg2 b47) (neg2 b45) b63
  have b51 : v 51 := u4x0 h.g6.c1282 b54 b59 b61
  have b53 : ¬ v 53 := u3x2 (d1797 v h) (neg2 b51) (neg2 b7)
  have b56 : ¬ v 56 := u4x3 h.g2.c515 (neg2 b30) (neg2 b35) (neg2 b51)
  exact u4x4 h.g7.c1320 b53 b66 b67 b56

theorem d3915 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 8 ∨ ¬ v 62 ∨ v 63 ∨ v 48 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b49 : ¬ v 49 := u4x0 (d3909 v h) b63 b48 (neg2 b92)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b47 : v 47 := u4x0 (d3817 v h) (neg2 b7) b48 b49
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b5 : ¬ v 5 := u6x4 (d2608 v h) b48 b49 b63 (neg2 b7) b66
  have b89 : ¬ v 89 := u5x2 (d1594 v h) (neg2 b62) (neg2 b45) (neg2 b46) (neg2 b92)
  have b64 : v 64 := u3x2 (d1838 v h) b5 (neg2 b62)
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b35 : v 35 := u5x0 (d3894 v h) b66 (neg2 b11) (neg2 b7) (neg2 b92)
  have b29 : ¬ v 29 := u6x0 (d3910 v h) (neg2 b35) (neg2 b46) b8 (neg2 b7) (neg2 b92)
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b71 : ¬ v 71 := u4x3 h.g5.c932 b29 b33 b60
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b30 : v 30 := u4x0 h.g5.c961 b33 (neg2 b70) b61
  have b65 : ¬ v 65 := u6x0 (d3911 v h) (neg2 b64) (neg2 b46) (neg2 b47) (neg2 b7) (neg2 b92)
  have b6 : v 6 := u14x0 (d3914 v h) b65 (neg2 b30) (neg2 b31) (neg2 b35) (neg2 b88) b66 b61 (neg2 b47) (neg2 b7) (neg2 b45) b49 b63 (neg2 b68)
  have b24 : ¬ v 24 := u6x0 (d1551 v h) (neg2 b47) (neg2 b45) (neg2 b6) b60 (neg2 b68)
  have b14 : ¬ v 14 := u5x3 (d1622 v h) (neg2 b35) b71 (neg2 b6) (neg2 b88)
  have b67 : ¬ v 67 := u4x2 h.g4.c890 b24 b63 (neg2 b68)
  exact u3x3 (d1866 v h) b67 b14 b8

theorem d3916 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 62 ∨ v 63 ∨ v 48 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b66 : v 66 := u6x0 (d3915 v h) b8 (neg2 b62) b63 b48 (neg2 b92)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b89 : ¬ v 89 := u4x0 (d3819 v h) (neg2 b23) (neg2 b62) (neg2 b68)
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b30 : v 30 := u4x0 h.g5.c961 b33 (neg2 b70) b61
  have b5 : ¬ v 5 := u3x1 (d1778 v h) (neg2 b31) (neg2 b30)
  have b24 : ¬ v 24 := u4x1 h.g1.c385 (neg2 b23) (neg2 b30) (neg2 b31)
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  have b27 : v 27 := u4x2 h.g4.c893 b24 b63 (neg2 b68)
  exact u3x3 (d1775 v h) (neg2 b27) (neg2 b11) (neg2 b23)

theorem d3917 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 62 ∨ v 63 ∨ v 48 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u5x0 (d3916 v h) (neg2 b62) b63 b48 (neg2 b92)
  have b49 : ¬ v 49 := u4x0 (d3909 v h) b63 b48 (neg2 b92)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b47 : v 47 := u4x0 (d3817 v h) (neg2 b7) b48 b49
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b5 : ¬ v 5 := u6x4 (d2608 v h) b48 b49 b63 (neg2 b7) b66
  have b65 : ¬ v 65 := u5x0 (d3795 v h) (neg2 b8) (neg2 b46) (neg2 b47) (neg2 b92)
  exact u7x7 (d1541 v h) b65 b63 b5 (neg2 b7) (neg2 b8) b75 (neg2 b92)

theorem d3918 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 88 ∨ ¬ v 66 ∨ ¬ v 62 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b6 : ¬ v 6 := u7x0 (d2282 v h) (neg2 b35) (neg2 b31) (neg2 b92) (neg2 b5) (neg2 b7) (neg2 b88)
  have b59 : ¬ v 59 := u6x0 (d2281 v h) (neg2 b35) (neg2 b31) (neg2 b5) (neg2 b7) (neg2 b88)
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  have b61 : ¬ v 61 := u5x0 (d3734 v h) (neg2 b62) (neg2 b66) b6 (neg2 b92)
  exact u4x4 h.g5.c958 b30 b33 b59 b61

theorem d3919 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 63 ∨ v 48 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b49 : ¬ v 49 := u4x0 (d3909 v h) b63 b48 (neg2 b92)
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b66 : v 66 := u5x0 (d3917 v h) (neg2 b62) b63 b48 (neg2 b92)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b89 : ¬ v 89 := u4x0 (d3819 v h) (neg2 b23) (neg2 b62) (neg2 b68)
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b5 : ¬ v 5 := u5x0 (d3918 v h) (neg2 b88) (neg2 b66) (neg2 b62) (neg2 b92)
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  have b6 : ¬ v 6 := u5x1 (d1563 v h) (neg2 b66) (neg2 b11) b63 (neg2 b68)
  have b27 : ¬ v 27 := u3x0 (d1775 v h) (neg2 b11) (neg2 b23)
  have b61 : ¬ v 61 := u5x0 (d3734 v h) (neg2 b62) (neg2 b66) b6 (neg2 b92)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b24 : v 24 := u4x0 h.g5.c902 (neg2 b66) b27 (neg2 b68)
  have b30 : v 30 := u4x0 h.g5.c961 b33 (neg2 b70) b61
  exact u7x7 (d2116 v h) (neg2 b30) (neg2 b24) b59 b49 (neg2 b45) b61 (neg2 b31)

theorem d3920 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 61 ∨ ¬ v 29 ∨ ¬ v 45 ∨ v 49 ∨ v 48 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b44 : v 44 := u4x0 h.g6.c1182 b47 b48 b49
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b30 : ¬ v 30 := u4x1 h.g2.c484 (neg2 b29) (neg2 b43) (neg2 b44)
  exact u5x5 (d3140 v h) b31 b30 b6 b61 b33

theorem d3921 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 63 ∨ v 48 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b49 : ¬ v 49 := u4x0 (d3909 v h) b63 b48 (neg2 b92)
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b62 : ¬ v 62 := u4x0 (d3919 v h) b63 b48 (neg2 b92)
  have b29 : v 29 := u4x0 h.g5.c931 b33 b60 b62
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b47 : v 47 := u7x0 (d3920 v h) b61 (neg2 b29) (neg2 b45) b49 b48 b33
  have b52 : ¬ v 52 := u4x2 h.g3.c580 (neg2 b45) (neg2 b47) (neg2 b54)
  have b53 : ¬ v 53 := u4x2 h.g3.c583 (neg2 b46) (neg2 b47) (neg2 b54)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b88 : ¬ v 88 := u3x0 h.g7.c1411 (neg2 b79) b52
  have b65 : v 65 := u4x3 h.g7.c1294 b52 b63 (neg2 b79)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b19 : ¬ v 19 := u4x1 h.g1.c352 (neg2 b18) (neg2 b46) (neg2 b47)
  have b26 : ¬ v 26 := u4x1 h.g2.c433 (neg2 b24) (neg2 b45) (neg2 b47)
  have b15 : v 15 := u4x0 h.g4.c769 b19 b60 b62
  have b35 : v 35 := u6x0 (d3037 v h) b19 b31 (neg2 b89) (neg2 b65) b63
  have b7 : ¬ v 7 := u11x0 (d3823 v h) b19 b26 (neg2 b89) b66 b62 b48 b49 b8 b63 (neg2 b92)
  exact u7x7 (d2179 v h) (neg2 b92) (neg2 b46) b7 (neg2 b35) (neg2 b15) (neg2 b18) (neg2 b29)

theorem d3922 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 48 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b49 : ¬ v 49 := u4x0 (d3909 v h) b63 b48 (neg2 b92)
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b62 : ¬ v 62 := u4x0 (d3919 v h) b63 b48 (neg2 b92)
  have b29 : v 29 := u4x0 h.g5.c931 b33 b60 b62
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b8 : v 8 := u4x0 (d3921 v h) b63 b48 (neg2 b92)
  have b47 : v 47 := u4x0 (d3858 v h) b49 b48 (neg2 b8)
  have b53 : ¬ v 53 := u5x4 (d1496 v h) (neg2 b46) (neg2 b8) b60 b62
  have b65 : ¬ v 65 := u5x0 (d3795 v h) (neg2 b8) (neg2 b46) (neg2 b47) (neg2 b92)
  have b52 : ¬ v 52 := u4x2 h.g3.c580 (neg2 b45) (neg2 b47) (neg2 b54)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b79 : ¬ v 79 := u4x2 h.g7.c1294 b52 b63 b65
  exact u3x3 h.g8.c1448 b78 b79 b80

theorem d3923 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 49 ∨ ¬ v 62 ∨ v 48 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b63 : v 63 := u3x0 (d3922 v h) b48 (neg2 b92)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b31 : v 31 := u6x2 (d2935 v h) b33 (neg2 b92) (neg2 b63) (neg2 b7) b8
  have b47 : v 47 := u7x5 (d3764 v h) b8 (neg2 b7) b48 (neg2 b49) (neg2 b63) (neg2 b92)
  have b5 : ¬ v 5 := u7x4 (d2944 v h) (neg2 b49) (neg2 b63) (neg2 b47) (neg2 b7) b8 b48
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b64 : v 64 := u3x2 (d1838 v h) b5 (neg2 b62)
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b21 : v 21 := u4x3 h.g4.c819 b18 (neg2 b63) (neg2 b64)
  have b30 : v 30 := u4x0 h.g5.c961 b33 (neg2 b70) b61
  exact u4x4 h.g1.c305 (neg2 b16) (neg2 b21) (neg2 b30) (neg2 b35)

theorem d3924 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 46 ∨ ¬ v 47 ∨ ¬ v 49 ∨ ¬ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b56 : ¬ v 56 := u4x3 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b54)
  have b53 : ¬ v 53 := u4x2 h.g3.c583 (neg2 b46) (neg2 b47) (neg2 b54)
  exact u5x5 (d2415 v h) b53 b56 b78 b66 (neg2 b92)

theorem d3925 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 62 ∨ v 48 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b63 : v 63 := u3x0 (d3922 v h) b48 (neg2 b92)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b89 : ¬ v 89 := u2x0 h.g7.c1412 b65
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b8 : v 8 := u5x0 (d3923 v h) (neg2 b49) (neg2 b62) b48 (neg2 b92)
  have b87 : ¬ v 87 := u3x0 (d3880 v h) (neg2 b8) (neg2 b7)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b14 : ¬ v 14 := u4x1 (d2285 v h) (neg2 b63) (neg2 b8) (neg2 b64)
  have b50 : ¬ v 50 := u5x0 (d3882 v h) (neg2 b64) (neg2 b8) b18 (neg2 b63)
  have b6 : v 6 := u7x0 (d3881 v h) b14 (neg2 b8) (neg2 b7) (neg2 b62) b48 (neg2 b63)
  have b11 : v 11 := u4x1 (d1740 v h) (neg2 b62) (neg2 b8) (neg2 b6)
  have b35 : v 35 := u5x0 (d3894 v h) b66 (neg2 b11) (neg2 b7) (neg2 b92)
  have b29 : ¬ v 29 := u5x4 (d1942 v h) (neg2 b63) (neg2 b64) (neg2 b35) (neg2 b8)
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b45 : ¬ v 45 := u4x2 h.g2.c498 (neg2 b31) (neg2 b35) (neg2 b49)
  have b47 : v 47 := u4x1 h.g6.c1207 b45 b48 b65
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b46 : v 46 := u4x0 h.g6.c1217 b66 b48 (neg2 b77)
  have b54 : ¬ v 54 := u6x0 (d3924 v h) (neg2 b46) (neg2 b47) (neg2 b49) (neg2 b63) (neg2 b92)
  have b79 : v 79 := u4x2 (d1672 v h) b50 b54 b60
  have b56 : v 56 := u4x3 h.g6.c1257 b50 b54 b60
  have b52 : v 52 := u3x2 h.g7.c1411 (neg2 b88) (neg2 b79)
  exact u4x4 h.g2.c519 (neg2 b31) (neg2 b35) (neg2 b52) (neg2 b56)

theorem d3926 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 46 ∨ ¬ v 47 ∨ ¬ v 62 ∨ ¬ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b31 : v 31 := u6x2 (d2935 v h) b33 (neg2 b92) (neg2 b63) (neg2 b7) b8
  have b5 : ¬ v 5 := u7x5 (d2948 v h) (neg2 b92) (neg2 b46) (neg2 b63) (neg2 b47) (neg2 b7) b8
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b64 : v 64 := u3x2 (d1838 v h) b5 (neg2 b62)
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b21 : v 21 := u4x3 h.g4.c819 b18 (neg2 b63) (neg2 b64)
  have b30 : v 30 := u4x0 h.g5.c961 b33 (neg2 b70) b61
  exact u4x4 h.g1.c305 (neg2 b16) (neg2 b21) (neg2 b30) (neg2 b35)

theorem d3927 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ ¬ v 31 ∨ ¬ v 35 ∨ ¬ v 88 ∨ ¬ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : ¬ v 78 := u2x0 (d3062 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b56 : v 56 := u5x1 (d2415 v h) b53 b78 b66 (neg2 b92)
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b52 : ¬ v 52 := u4x2 h.g2.c519 (neg2 b31) (neg2 b35) (neg2 b56)
  exact u3x3 h.g7.c1411 (neg2 b88) (neg2 b79) b52

theorem d3928 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 48 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b63 : v 63 := u3x0 (d3922 v h) b48 (neg2 b92)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b89 : ¬ v 89 := u2x0 h.g7.c1412 b65
  have b49 : ¬ v 49 := u4x0 (d3925 v h) (neg2 b62) b48 (neg2 b92)
  have b47 : v 47 := u5x0 (d3884 v h) b48 b49 (neg2 b16) (neg2 b15)
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b8 : v 8 := u6x0 (d3926 v h) (neg2 b46) (neg2 b47) (neg2 b62) (neg2 b63) (neg2 b92)
  have b87 : ¬ v 87 := u3x0 (d3880 v h) (neg2 b8) (neg2 b7)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b14 : ¬ v 14 := u4x1 (d2285 v h) (neg2 b63) (neg2 b8) (neg2 b64)
  have b6 : v 6 := u7x0 (d3881 v h) b14 (neg2 b8) (neg2 b7) (neg2 b62) b48 (neg2 b63)
  have b11 : v 11 := u4x1 (d1740 v h) (neg2 b62) (neg2 b8) (neg2 b6)
  have b35 : v 35 := u5x0 (d3894 v h) b66 (neg2 b11) (neg2 b7) (neg2 b92)
  have b29 : ¬ v 29 := u5x4 (d1942 v h) (neg2 b63) (neg2 b64) (neg2 b35) (neg2 b8)
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b53 : v 53 := u6x0 (d3927 v h) (neg2 b31) (neg2 b35) (neg2 b88) (neg2 b63) (neg2 b92)
  have b54 : ¬ v 54 := u4x3 h.g3.c583 (neg2 b46) (neg2 b47) (neg2 b53)
  have b55 : ¬ v 55 := u4x3 h.g0.c143 (neg2 b7) (neg2 b11) (neg2 b53)
  have b52 : ¬ v 52 := u4x2 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b53)
  exact u4x4 h.g7.c1315 b52 b54 b55 b65

theorem d3929 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 49 ∨ v 48 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b63 : v 63 := u3x0 (d3922 v h) b48 (neg2 b92)
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b62 : ¬ v 62 := u3x0 (d3928 v h) b48 (neg2 b92)
  have b29 : v 29 := u4x0 h.g5.c931 b33 b60 b62
  have b30 : ¬ v 30 := u3x1 (d2061 v h) (neg2 b63) (neg2 b29)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b47 : v 47 := u6x2 (d3874 v h) b8 b48 (neg2 b49) (neg2 b63) (neg2 b92)
  have b32 : v 32 := u7x1 (d2943 v h) (neg2 b92) b30 (neg2 b49) (neg2 b63) (neg2 b47) b8
  have b59 : v 59 := u4x2 h.g5.c958 b30 b33 b61
  have b71 : v 71 := u4x1 (d2979 v h) b30 b61 b33
  have b18 : ¬ v 18 := u4x1 h.g1.c297 (neg2 b15) (neg2 b29) (neg2 b32)
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b64 : v 64 := u4x2 h.g5.c986 b31 b33 (neg2 b71)
  have b21 : ¬ v 21 := u3x0 (d1806 v h) (neg2 b14) (neg2 b15)
  exact u4x4 h.g4.c819 b18 (neg2 b63) (neg2 b64) b21

theorem d3930 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 48 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b62 : ¬ v 62 := u3x0 (d3928 v h) b48 (neg2 b92)
  have b29 : v 29 := u4x0 h.g5.c931 b33 b60 b62
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b63 : v 63 := u3x0 (d3922 v h) b48 (neg2 b92)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b35 : v 35 := u4x1 (d2932 v h) b32 (neg2 b92) (neg2 b63)
  have b64 : v 64 := u4x2 h.g5.c985 b31 b33 b65
  exact u5x5 (d1942 v h) (neg2 b63) (neg2 b64) (neg2 b35) (neg2 b8) (neg2 b29)

theorem d3931 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b63 : v 63 := u3x0 (d3922 v h) b48 (neg2 b92)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b62 : ¬ v 62 := u3x0 (d3928 v h) b48 (neg2 b92)
  have b29 : v 29 := u4x0 h.g5.c931 b33 b60 b62
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b30 : ¬ v 30 := u3x1 (d2061 v h) (neg2 b63) (neg2 b29)
  have b8 : ¬ v 8 := u3x0 (d3930 v h) b48 (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b49 : ¬ v 49 := u4x1 (d3929 v h) b8 b48 (neg2 b92)
  have b47 : v 47 := u6x0 (d3057 v h) (neg2 b16) (neg2 b15) b61 b62 b48
  have b70 : ¬ v 70 := u4x2 h.g5.c961 b30 b33 b61
  have b59 : v 59 := u4x2 h.g5.c958 b30 b33 b61
  have b71 : v 71 := u4x1 (d2979 v h) b30 b61 b33
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b21 : ¬ v 21 := u8x3 (d2169 v h) (neg2 b63) b8 b70 b60 (neg2 b92) (neg2 b46) (neg2 b47)
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b64 : v 64 := u4x2 h.g5.c986 b31 b33 (neg2 b71)
  have b18 : ¬ v 18 := u5x2 (d2100 v h) (neg2 b63) (neg2 b92) (neg2 b14) (neg2 b29)
  exact u4x4 h.g4.c819 b18 (neg2 b63) (neg2 b64) b21

theorem d3932 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 66 ∨ ¬ v 62 ∨ v 8 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b48 : v 48 := u2x0 (d3931 v h) (neg2 b92)
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  have b44 : v 44 := u4x0 h.g6.c1177 b47 (neg2 b76) b61
  have b11 : ¬ v 11 := u3x1 (d1793 v h) (neg2 b44) (neg2 b48)
  have b5 : v 5 := u3x1 (d1844 v h) (neg2 b62) b11
  have b45 : ¬ v 45 := u6x0 (d2378 v h) b47 b61 (neg2 b92) (neg2 b7) (neg2 b5)
  have b89 : ¬ v 89 := u11x1 (d3372 v h) (neg2 b44) b33 (neg2 b92) b61 (neg2 b49) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  exact u6x6 (d2414 v h) b45 b89 (neg2 b76) (neg2 b7) b47 (neg2 b92)

theorem d3933 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 88 ∨ ¬ v 5 ∨ v 66 ∨ ¬ v 7 ∨ v 8 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b48 : v 48 := u2x0 (d3931 v h) (neg2 b92)
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b32 : ¬ v 32 := u6x0 (d3141 v h) b61 b6 (neg2 b7) (neg2 b5) b33
  exact u12x12 (d3302 v h) (neg2 b92) (neg2 b88) b32 b8 b75 (neg2 b49) b33 b66 b6 (neg2 b5) b63 (neg2 b7)

theorem d3934 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 29 ∨ v 31 ∨ v 66 ∨ ¬ v 62 ∨ v 8 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b47 : v 47 := u7x0 (d3932 v h) b66 (neg2 b62) b8 (neg2 b49) b63 (neg2 b92)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b48 : v 48 := u2x0 (d3931 v h) (neg2 b92)
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b11 : ¬ v 11 := u5x2 (d3894 v h) b35 b66 (neg2 b7) (neg2 b92)
  have b34 : v 34 := u4x2 h.g5.c993 b31 b33 b35
  have b5 : v 5 := u3x1 (d1844 v h) (neg2 b62) b11
  have b12 : ¬ v 12 := u3x1 (d1817 v h) (neg2 b34) (neg2 b29)
  have b89 : ¬ v 89 := u12x1 (d3373 v h) (neg2 b47) b61 (neg2 b92) (neg2 b48) b8 (neg2 b49) b33 b66 (neg2 b5) b63 (neg2 b7)
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b6 : v 6 := u9x0 (d3933 v h) (neg2 b88) (neg2 b5) b66 (neg2 b7) b8 (neg2 b49) b63 (neg2 b92)
  have b73 : ¬ v 73 := u7x0 (d1619 v h) (neg2 b6) (neg2 b14) (neg2 b7) (neg2 b5) (neg2 b88) b66
  have b45 : ¬ v 45 := u4x2 h.g1.c246 (neg2 b6) (neg2 b14) (neg2 b49)
  have b46 : ¬ v 46 := u13x0 (d3399 v h) b73 (neg2 b88) b33 (neg2 b92) (neg2 b68) b61 (neg2 b14) b66 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d3935 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 31 ∨ v 66 ∨ ¬ v 62 ∨ v 8 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b47 : v 47 := u7x0 (d3932 v h) b66 (neg2 b62) b8 (neg2 b49) b63 (neg2 b92)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b48 : v 48 := u2x0 (d3931 v h) (neg2 b92)
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b35 : v 35 := u9x0 (d3934 v h) (neg2 b29) b31 b66 (neg2 b62) b8 (neg2 b49) b63 (neg2 b92)
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b34 : ¬ v 34 := u4x0 h.g2.c504 (neg2 b35) (neg2 b48) (neg2 b49)
  have b59 : ¬ v 59 := u3x0 (d1869 v h) b14 b8
  have b30 : v 30 := u4x0 h.g5.c964 b33 b34 b61
  have b65 : v 65 := u4x3 h.g5.c991 b31 b33 b34
  have b56 : ¬ v 56 := u7x0 (d2897 v h) b59 (neg2 b30) (neg2 b35) b61 (neg2 b49) (neg2 b47)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b54 : v 54 := u4x1 h.g6.c1257 b50 b60 b56
  have b53 : v 53 := u5x0 (d2415 v h) b56 b78 b66 (neg2 b92)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b19 : ¬ v 19 := u4x1 h.g1.c373 (neg2 b18) (neg2 b53) (neg2 b54)
  exact u4x4 h.g4.c796 b16 b19 b59 b61

theorem d3936 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 66 ∨ ¬ v 62 ∨ v 8 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : v 47 := u7x0 (d3932 v h) b66 (neg2 b62) b8 (neg2 b49) b63 (neg2 b92)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b48 : v 48 := u2x0 (d3931 v h) (neg2 b92)
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b5 : ¬ v 5 := u12x9 (d3373 v h) (neg2 b47) (neg2 b89) b61 (neg2 b92) (neg2 b48) b8 (neg2 b49) b33 b66 b63 (neg2 b7)
  exact u3x3 h.g7.c1413 (neg2 b89) (neg2 b62) b5

theorem d3937 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 66 ∨ ¬ v 62 ∨ v 8 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u7x0 (d3936 v h) b66 (neg2 b62) b8 (neg2 b49) b63 (neg2 b92)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b29 : ¬ v 29 := u8x0 (d3935 v h) b31 b66 (neg2 b62) b8 (neg2 b49) b63 (neg2 b92)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  exact u4x4 (d1680 v h) b29 b33 b70 b60

theorem d3938 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 62 ∨ v 8 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b48 : v 48 := u2x0 (d3931 v h) (neg2 b92)
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b89 : ¬ v 89 := u7x0 (d3936 v h) b66 (neg2 b62) b8 (neg2 b49) b63 (neg2 b92)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b31 : v 31 := u7x0 (d3937 v h) b66 (neg2 b62) b8 (neg2 b49) b63 (neg2 b92)
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b11 : ¬ v 11 := u9x0 (d2758 v h) b61 (neg2 b92) (neg2 b88) (neg2 b48) (neg2 b7) (neg2 b31) (neg2 b49) b75
  have b71 : ¬ v 71 := u4x3 h.g5.c932 b29 b33 b60
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b5 : v 5 := u3x1 (d1844 v h) (neg2 b62) b11
  have b6 : v 6 := u12x8 (d3311 v h) b61 b71 (neg2 b92) (neg2 b88) b75 (neg2 b49) b33 b66 (neg2 b5) b63 (neg2 b7)
  exact u7x7 (d2282 v h) (neg2 b6) (neg2 b35) (neg2 b31) (neg2 b92) (neg2 b5) (neg2 b7) (neg2 b88)

theorem d3939 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 8 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b48 : v 48 := u2x0 (d3931 v h) (neg2 b92)
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b66 : v 66 := u6x0 (d3938 v h) (neg2 b62) b8 (neg2 b49) b63 (neg2 b92)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b89 : ¬ v 89 := u4x0 (d3819 v h) (neg2 b23) (neg2 b62) (neg2 b68)
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b5 : ¬ v 5 := u5x0 (d3918 v h) (neg2 b88) (neg2 b66) (neg2 b62) (neg2 b92)
  have b11 : ¬ v 11 := u9x0 (d2758 v h) b61 (neg2 b92) (neg2 b88) (neg2 b48) (neg2 b7) (neg2 b31) (neg2 b49) b75
  exact u3x3 (d1844 v h) (neg2 b62) b5 b11

theorem d3940 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b48 : v 48 := u2x0 (d3931 v h) (neg2 b92)
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b62 : ¬ v 62 := u5x0 (d3939 v h) b8 (neg2 b49) b63 (neg2 b92)
  have b29 : v 29 := u4x0 h.g5.c931 b33 b60 b62
  have b47 : v 47 := u4x1 h.g6.c1147 b43 b60 b62
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  have b55 : ¬ v 55 := u4x3 h.g3.c586 (neg2 b47) (neg2 b48) (neg2 b54)
  have b56 : ¬ v 56 := u4x3 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b54)
  have b52 : v 52 := u4x0 h.g7.c1299 b63 b55 b56
  have b53 : v 53 := u5x0 (d2415 v h) b56 b78 b66 (neg2 b92)
  have b45 : ¬ v 45 := u4x0 h.g3.c580 (neg2 b47) (neg2 b52) (neg2 b54)
  have b46 : ¬ v 46 := u4x0 h.g3.c583 (neg2 b47) (neg2 b53) (neg2 b54)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b65 : v 65 := u4x3 h.g6.c1186 b45 b63 (neg2 b76)
  have b88 : ¬ v 88 := u3x0 h.g7.c1410 (neg2 b76) b45
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b19 : ¬ v 19 := u4x1 h.g1.c373 (neg2 b18) (neg2 b53) (neg2 b54)
  have b35 : v 35 := u7x1 (d3898 v h) (neg2 b89) (neg2 b53) (neg2 b54) b31 b63 (neg2 b92)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b15 : v 15 := u4x0 h.g4.c769 b19 b60 b62
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b30 : v 30 := u4x0 (d2979 v h) b71 b61 b33
  have b21 : ¬ v 21 := u4x1 h.g1.c300 (neg2 b15) (neg2 b29) (neg2 b35)
  have b16 : ¬ v 16 := u4x1 h.g1.c295 (neg2 b15) (neg2 b29) (neg2 b30)
  have b59 : ¬ v 59 := u3x0 (d1869 v h) b14 b8
  exact u4x4 h.g4.c798 b16 b19 b59 b21

theorem d3941 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 32 ∨ ¬ v 29 ∨ v 66 ∨ ¬ v 49 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b48 : v 48 := u2x0 (d3931 v h) (neg2 b92)
  have b35 : ¬ v 35 := u4x1 h.g2.c489 (neg2 b29) (neg2 b43) (neg2 b49)
  exact u6x6 (d3749 v h) b32 (neg2 b48) (neg2 b43) b66 b35 (neg2 b92)

theorem d3944 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 61 ∨ ¬ v 7 ∨ ¬ v 62 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  have b6 : v 6 := u3x2 h.g7.c1414 (neg2 b89) (neg2 b61)
  exact u4x4 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d3946 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 66 ∨ ¬ v 62 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b8 : v 8 := u4x0 (d3940 v h) (neg2 b49) b63 (neg2 b92)
  have b48 : v 48 := u2x0 (d3931 v h) (neg2 b92)
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  have b61 : ¬ v 61 := u5x1 (d3944 v h) (neg2 b89) (neg2 b7) (neg2 b62) (neg2 b8)
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b32 : v 32 := u11x1 (d3312 v h) (neg2 b92) (neg2 b8) (neg2 b49) b33 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  exact u6x6 (d3141 v h) (neg2 b32) b61 b6 (neg2 b7) (neg2 b5) b33

theorem d3947 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 32 ∨ v 66 ∨ ¬ v 62 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b8 : v 8 := u4x0 (d3940 v h) (neg2 b49) b63 (neg2 b92)
  have b48 : v 48 := u2x0 (d3931 v h) (neg2 b92)
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b6 : ¬ v 6 := u4x3 (d1740 v h) (neg2 b62) b11 (neg2 b8)
  have b5 : v 5 := u3x1 (d1844 v h) (neg2 b62) b11
  exact u11x11 (d3312 v h) (neg2 b92) b32 (neg2 b8) (neg2 b49) b33 b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)

theorem d3948 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 66 ∨ ¬ v 62 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u6x0 (d3946 v h) b66 (neg2 b62) (neg2 b49) b63 (neg2 b92)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b8 : v 8 := u4x0 (d3940 v h) (neg2 b49) b63 (neg2 b92)
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b43 : ¬ v 43 := u6x0 (d3941 v h) b32 (neg2 b29) b66 (neg2 b49) (neg2 b92)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b11 : v 11 := u7x0 (d3947 v h) b32 b66 (neg2 b62) (neg2 b49) b63 (neg2 b92)
  have b12 : ¬ v 12 := u4x3 h.g0.c17 (neg2 b7) (neg2 b11) (neg2 b8)
  have b35 : v 35 := u5x0 (d3894 v h) b66 (neg2 b11) (neg2 b7) (neg2 b92)
  have b5 : v 5 := u9x2 (d3903 v h) (neg2 b29) (neg2 b11) (neg2 b35) (neg2 b7) (neg2 b8) (neg2 b49) b63 (neg2 b92)
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b61 : v 61 := u12x0 (d3311 v h) b71 (neg2 b92) (neg2 b88) b75 (neg2 b49) b33 b66 b6 (neg2 b5) b63 (neg2 b7)
  exact u5x5 (d2308 v h) (neg2 b61) (neg2 b5) (neg2 b7) b12 (neg2 b92)

theorem d3949 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 31 ∨ ¬ v 35 ∨ v 71 ∨ ¬ v 88 ∨ ¬ v 62 ∨ ¬ v 49 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b48 : v 48 := u2x0 (d3931 v h) (neg2 b92)
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b30 : v 30 := u4x0 (d2979 v h) b71 b61 b33
  have b5 : ¬ v 5 := u3x1 (d1778 v h) (neg2 b31) (neg2 b30)
  have b44 : ¬ v 44 := u4x2 h.g2.c494 (neg2 b30) (neg2 b35) (neg2 b49)
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  exact u9x9 (d2758 v h) (neg2 b11) b61 (neg2 b92) (neg2 b88) (neg2 b48) (neg2 b7) (neg2 b31) (neg2 b49) b75

theorem d3950 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 62 ∨ ¬ v 8 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b48 : v 48 := u2x0 (d3931 v h) (neg2 b92)
  have b11 : v 11 := u4x1 (d1740 v h) (neg2 b62) (neg2 b8) (neg2 b6)
  have b5 : ¬ v 5 := u4x0 h.g0.c12 (neg2 b7) (neg2 b6) (neg2 b8)
  have b44 : ¬ v 44 := u3x0 (d1793 v h) (neg2 b11) (neg2 b48)
  have b75 : v 75 := u9x7 (d1565 v h) (neg2 b6) (neg2 b11) b63 b5 (neg2 b7) (neg2 b8) b60 (neg2 b92)
  exact u2x2 (d1883 v h) (neg2 b75) b44

theorem d3951 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 62 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b48 : v 48 := u2x0 (d3931 v h) (neg2 b92)
  have b8 : v 8 := u4x0 (d3940 v h) (neg2 b49) b63 (neg2 b92)
  have b6 : ¬ v 6 := u5x0 (d3950 v h) (neg2 b62) (neg2 b8) b63 (neg2 b92)
  have b43 : ¬ v 43 := u4x0 (d3267 v h) (neg2 b49) b6 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b89 : ¬ v 89 := u6x0 (d3946 v h) b66 (neg2 b62) (neg2 b49) b63 (neg2 b92)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b29 : ¬ v 29 := u6x0 (d3948 v h) b66 (neg2 b62) (neg2 b49) b63 (neg2 b92)
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b71 : ¬ v 71 := u4x3 h.g5.c932 b29 b33 b60
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b45 : ¬ v 45 := u4x2 h.g2.c498 (neg2 b31) (neg2 b35) (neg2 b49)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b61 : v 61 := u8x0 (d3949 v h) (neg2 b31) (neg2 b35) b71 (neg2 b88) (neg2 b62) (neg2 b49) (neg2 b92)
  have b12 : v 12 := u3x1 (d1862 v h) (neg2 b61) b6
  have b46 : ¬ v 46 := u4x2 h.g1.c248 (neg2 b8) (neg2 b12) (neg2 b48)
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  exact u3x3 h.g8.c1443 (neg2 b92) (neg2 b77) b46

theorem d3952 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b8 : v 8 := u4x0 (d3940 v h) (neg2 b49) b63 (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b48 : v 48 := u2x0 (d3931 v h) (neg2 b92)
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b6 : ¬ v 6 := u5x0 (d3950 v h) (neg2 b62) (neg2 b8) b63 (neg2 b92)
  have b66 : v 66 := u5x0 (d3951 v h) (neg2 b62) (neg2 b49) b63 (neg2 b92)
  have b5 : ¬ v 5 := u7x3 (d3344 v h) (neg2 b49) (neg2 b66) b6 b63 (neg2 b7) (neg2 b48)
  have b61 : ¬ v 61 := u5x0 (d3734 v h) (neg2 b62) (neg2 b66) b6 (neg2 b92)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b89 : ¬ v 89 := u3x0 h.g7.c1413 (neg2 b62) b5
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b71 : ¬ v 71 := u4x3 h.g5.c932 b29 b33 b60
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  exact u8x8 (d3949 v h) b61 (neg2 b31) (neg2 b35) b71 (neg2 b88) (neg2 b62) (neg2 b49) (neg2 b92)

theorem d3953 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b8 : v 8 := u4x0 (d3940 v h) (neg2 b49) b63 (neg2 b92)
  have b62 : ¬ v 62 := u4x0 (d3952 v h) (neg2 b49) b63 (neg2 b92)
  have b29 : v 29 := u4x0 h.g5.c931 b33 b60 b62
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  have b43 : ¬ v 43 := u6x0 (d3941 v h) b32 (neg2 b29) b66 (neg2 b49) (neg2 b92)
  have b47 : v 47 := u4x1 h.g6.c1147 b43 b60 b62
  have b56 : ¬ v 56 := u4x3 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b54)
  have b53 : v 53 := u5x0 (d2415 v h) b56 b78 b66 (neg2 b92)
  have b65 : v 65 := u6x0 (d2456 v h) b66 (neg2 b53) (neg2 b8) b62 b63
  have b18 : ¬ v 18 := u5x0 (d1495 v h) (neg2 b8) b60 b62 (neg2 b53)
  exact u3x3 h.g8.c1440 (neg2 b92) (neg2 b65) b18

theorem d3954 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 29 ∨ v 8 ∨ v 63 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b34 : ¬ v 34 := u4x1 h.g2.c488 (neg2 b29) (neg2 b43) (neg2 b48)
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b35 : v 35 := u4x3 h.g5.c975 b31 b63 b34
  exact u3x3 (d1818 v h) (neg2 b14) (neg2 b35) (neg2 b29)

theorem d3955 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 5 ∨ v 66 ∨ ¬ v 7 ∨ v 8 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b49 : ¬ v 49 := u3x0 (d3953 v h) b63 (neg2 b92)
  have b48 : v 48 := u2x0 (d3931 v h) (neg2 b92)
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b89 : ¬ v 89 := u11x0 (d3398 v h) b33 (neg2 b92) b61 b49 b66 b8 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b43 : ¬ v 43 := u5x0 (d3954 v h) (neg2 b29) b8 b63 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b47 : v 47 := u4x1 h.g6.c1149 b43 b60 b49
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b65 : ¬ v 65 := u6x0 (d3911 v h) (neg2 b64) (neg2 b46) (neg2 b47) (neg2 b7) (neg2 b92)
  exact u9x9 (d2171 v h) b63 (neg2 b92) (neg2 b88) b65 b8 (neg2 b5) (neg2 b46) (neg2 b29) (neg2 b7)

theorem d3956 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 62 ∨ v 8 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b49 : ¬ v 49 := u3x0 (d3953 v h) b63 (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b48 : v 48 := u2x0 (d3931 v h) (neg2 b92)
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b11 : ¬ v 11 := u6x0 (d3747 v h) (neg2 b7) (neg2 b48) b49 b66 (neg2 b92)
  have b5 : v 5 := u3x1 (d1844 v h) (neg2 b62) b11
  have b89 : ¬ v 89 := u11x0 (d3398 v h) b33 (neg2 b92) b61 b49 b66 b8 (neg2 b5) b63 (neg2 b7) (neg2 b48)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b29 : ¬ v 29 := u7x0 (d3955 v h) (neg2 b5) b66 (neg2 b7) b8 b63 (neg2 b92)
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  exact u8x8 (d2284 v h) b8 (neg2 b92) (neg2 b35) b66 (neg2 b31) (neg2 b5) (neg2 b7) (neg2 b88)

theorem d3957 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 8 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b66 : v 66 := u5x0 (d3956 v h) (neg2 b62) b8 b63 (neg2 b92)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b89 : ¬ v 89 := u4x0 (d3819 v h) (neg2 b23) (neg2 b62) (neg2 b68)
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b30 : v 30 := u4x0 h.g5.c961 b33 (neg2 b70) b61
  have b5 : ¬ v 5 := u5x0 (d3918 v h) (neg2 b88) (neg2 b66) (neg2 b62) (neg2 b92)
  have b24 : ¬ v 24 := u4x1 h.g1.c385 (neg2 b23) (neg2 b30) (neg2 b31)
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  have b27 : v 27 := u4x2 h.g4.c893 b24 b63 (neg2 b68)
  exact u3x3 (d1775 v h) (neg2 b27) (neg2 b11) (neg2 b23)

theorem d3958 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 8 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b62 : ¬ v 62 := u4x0 (d3957 v h) b8 b63 (neg2 b92)
  have b29 : v 29 := u4x0 h.g5.c931 b33 b60 b62
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  have b49 : ¬ v 49 := u3x0 (d3953 v h) b63 (neg2 b92)
  have b48 : v 48 := u2x0 (d3931 v h) (neg2 b92)
  have b43 : ¬ v 43 := u5x0 (d3954 v h) (neg2 b29) b8 b63 (neg2 b48)
  have b47 : v 47 := u4x1 h.g6.c1149 b43 b60 b49
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b53 : ¬ v 53 := u4x2 h.g3.c583 (neg2 b46) (neg2 b47) (neg2 b54)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b5 : ¬ v 5 := u7x1 (d3955 v h) (neg2 b29) b66 (neg2 b7) b8 b63 (neg2 b92)
  have b35 : ¬ v 35 := u6x1 (d3910 v h) (neg2 b29) (neg2 b46) b8 (neg2 b7) (neg2 b92)
  have b18 : v 18 := u7x3 (d2170 v h) b5 (neg2 b46) (neg2 b47) (neg2 b29) (neg2 b79) (neg2 b7)
  have b64 : v 64 := u4x2 h.g5.c969 b31 b63 b35
  exact u6x6 (d3912 v h) (neg2 b18) (neg2 b64) (neg2 b46) b61 (neg2 b47) (neg2 b7)

theorem d3959 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 5 ∨ v 8 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b7 : ¬ v 7 := u4x0 (d3958 v h) b8 b63 (neg2 b92)
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b62 : ¬ v 62 := u4x0 (d3957 v h) b8 b63 (neg2 b92)
  have b29 : v 29 := u4x0 h.g5.c931 b33 b60 b62
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  have b49 : ¬ v 49 := u3x0 (d3953 v h) b63 (neg2 b92)
  have b48 : v 48 := u2x0 (d3931 v h) (neg2 b92)
  have b43 : ¬ v 43 := u5x0 (d3954 v h) (neg2 b29) b8 b63 (neg2 b48)
  have b47 : v 47 := u4x1 h.g6.c1149 b43 b60 b49
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b53 : ¬ v 53 := u4x2 h.g3.c583 (neg2 b46) (neg2 b47) (neg2 b54)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b56 : v 56 := u5x1 (d2415 v h) b53 b78 b66 (neg2 b92)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b34 : v 34 := u4x2 h.g5.c993 b31 b33 b35
  have b32 : ¬ v 32 := u4x0 h.g2.c500 (neg2 b34) (neg2 b46) (neg2 b48)
  have b67 : v 67 := u4x2 h.g5.c996 b32 b66 b35
  have b11 : ¬ v 11 := u5x1 (d3770 v h) b32 b66 b35 (neg2 b92)
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b13 : v 13 := u3x2 (d1854 v h) b7 b11
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b52 : ¬ v 52 := u4x2 h.g0.c141 (neg2 b5) (neg2 b13) (neg2 b56)
  have b26 : v 26 := u4x1 h.g4.c881 b23 (neg2 b67) (neg2 b68)
  have b88 : ¬ v 88 := u3x0 h.g7.c1411 (neg2 b79) b52
  have b45 : ¬ v 45 := u4x2 h.g2.c433 (neg2 b24) (neg2 b26) (neg2 b47)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  exact u5x5 (d2007 v h) b45 b75 b49 (neg2 b89) b63

theorem d3960 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 8 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b49 : ¬ v 49 := u3x0 (d3953 v h) b63 (neg2 b92)
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b62 : ¬ v 62 := u4x0 (d3957 v h) b8 b63 (neg2 b92)
  have b29 : v 29 := u4x0 h.g5.c931 b33 b60 b62
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b48 : v 48 := u2x0 (d3931 v h) (neg2 b92)
  have b43 : ¬ v 43 := u5x0 (d3954 v h) (neg2 b29) b8 b63 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b47 : v 47 := u4x1 h.g6.c1149 b43 b60 b49
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b35 : v 35 := u5x0 (d3959 v h) (neg2 b5) b8 b63 (neg2 b92)
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b59 : ¬ v 59 := u3x0 (d1869 v h) b14 b8
  have b67 : v 67 := u3x0 (d1866 v h) b14 b8
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b65 : v 65 := u4x3 h.g5.c991 b31 b33 b34
  have b45 : ¬ v 45 := u6x3 (d1596 v h) b59 b49 (neg2 b5) (neg2 b24) (neg2 b68)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b89 : ¬ v 89 := u5x3 (d2007 v h) b45 b75 b49 b63
  have b88 : ¬ v 88 := u12x2 (d3839 v h) (neg2 b18) (neg2 b46) b34 (neg2 b47) b66 b62 (neg2 b48) b61 b63 (neg2 b35) (neg2 b92)
  exact u3x3 h.g7.c1395 b87 b88 b89

theorem d3961 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 8 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b5 : ¬ v 5 := u4x0 (d3960 v h) b8 b63 (neg2 b92)
  have b49 : ¬ v 49 := u3x0 (d3953 v h) b63 (neg2 b92)
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b62 : ¬ v 62 := u4x0 (d3957 v h) b8 b63 (neg2 b92)
  have b29 : v 29 := u4x0 h.g5.c931 b33 b60 b62
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b48 : v 48 := u2x0 (d3931 v h) (neg2 b92)
  have b43 : ¬ v 43 := u5x0 (d3954 v h) (neg2 b29) b8 b63 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b47 : v 47 := u4x1 h.g6.c1149 b43 b60 b49
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b34 : v 34 := u4x2 h.g5.c993 b31 b33 b35
  have b64 : v 64 := u4x2 h.g5.c969 b31 b63 b35
  have b32 : ¬ v 32 := u4x0 h.g2.c500 (neg2 b34) (neg2 b46) (neg2 b48)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b11 : ¬ v 11 := u5x1 (d3770 v h) b32 b66 b35 (neg2 b92)
  have b30 : v 30 := u4x0 (d2979 v h) b71 b61 b33
  have b65 : v 65 := u3x2 (d1843 v h) b5 b11
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b19 : v 19 := u6x0 (d2148 v h) (neg2 b30) (neg2 b64) b61 (neg2 b65) (neg2 b29)
  exact u4x4 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b46) (neg2 b47)

theorem d3962 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b49 : ¬ v 49 := u3x0 (d3953 v h) b63 (neg2 b92)
  have b48 : v 48 := u2x0 (d3931 v h) (neg2 b92)
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b62 : ¬ v 62 := u4x0 (d3957 v h) b8 b63 (neg2 b92)
  have b29 : v 29 := u4x0 h.g5.c931 b33 b60 b62
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b43 : ¬ v 43 := u5x0 (d3954 v h) (neg2 b29) b8 b63 (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b47 : v 47 := u4x1 h.g6.c1149 b43 b60 b49
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b5 : ¬ v 5 := u4x0 (d3960 v h) b8 b63 (neg2 b92)
  have b35 : v 35 := u4x0 (d3961 v h) b8 b63 (neg2 b92)
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b59 : ¬ v 59 := u3x0 (d1869 v h) b14 b8
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b65 : v 65 := u4x3 h.g5.c991 b31 b33 b34
  have b13 : ¬ v 13 := u3x0 (d1782 v h) (neg2 b30) (neg2 b35)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b64 : v 64 := u3x2 (d1839 v h) b13 b5
  have b19 : ¬ v 19 := u4x1 h.g1.c352 (neg2 b18) (neg2 b46) (neg2 b47)
  exact u6x6 (d2148 v h) b19 (neg2 b30) (neg2 b64) b61 (neg2 b65) (neg2 b29)

theorem d3963 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 66 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b8 : v 8 := u3x0 (d3962 v h) b63 (neg2 b92)
  have b49 : ¬ v 49 := u3x0 (d3953 v h) b63 (neg2 b92)
  have b48 : v 48 := u2x0 (d3931 v h) (neg2 b92)
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b6 : ¬ v 6 := u5x0 (d3950 v h) (neg2 b62) (neg2 b8) b63 (neg2 b92)
  have b11 : ¬ v 11 := u6x0 (d3747 v h) (neg2 b7) (neg2 b48) b49 b66 (neg2 b92)
  have b5 : ¬ v 5 := u10x6 (d3328 v h) (neg2 b92) (neg2 b8) b49 b33 b66 b6 b63 (neg2 b7) (neg2 b48)
  exact u3x3 (d1844 v h) (neg2 b62) b5 b11

theorem d3964 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 5 ∨ ¬ v 29 ∨ v 66 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b62 : ¬ v 62 := u4x0 (d3963 v h) b66 b63 (neg2 b92)
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b8 : v 8 := u3x0 (d3962 v h) b63 (neg2 b92)
  have b48 : v 48 := u2x0 (d3931 v h) (neg2 b92)
  have b49 : ¬ v 49 := u3x0 (d3953 v h) b63 (neg2 b92)
  have b12 : ¬ v 12 := u6x0 (d2452 v h) b49 (neg2 b48) (neg2 b92) b66 (neg2 b8)
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b75 : ¬ v 75 := u3x0 (d1712 v h) (neg2 b30) (neg2 b29)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b53 : ¬ v 53 := u5x4 (d1496 v h) (neg2 b46) (neg2 b8) b60 b62
  have b43 : ¬ v 43 := u3x0 (d1827 v h) (neg2 b46) (neg2 b8)
  have b56 : v 56 := u5x1 (d2415 v h) b53 b78 b66 (neg2 b92)
  have b47 : v 47 := u4x1 h.g6.c1149 b43 b60 b49
  have b55 : ¬ v 55 := u4x3 h.g3.c586 (neg2 b47) (neg2 b48) (neg2 b54)
  have b65 : ¬ v 65 := u5x0 (d3795 v h) (neg2 b8) (neg2 b46) (neg2 b47) (neg2 b92)
  have b34 : v 34 := u4x2 h.g5.c991 b31 b33 b65
  have b6 : v 6 := u3x2 (d1861 v h) b12 b65
  have b52 : v 52 := u4x0 h.g7.c1297 b63 b55 b65
  have b11 : ¬ v 11 := u3x0 (d1781 v h) (neg2 b30) (neg2 b34)
  have b13 : ¬ v 13 := u4x1 h.g0.c141 (neg2 b5) (neg2 b52) (neg2 b56)
  exact u4x4 (d2561 v h) b13 (neg2 b6) (neg2 b8) b11

theorem d3965 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 29 ∨ v 66 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b8 : v 8 := u3x0 (d3962 v h) b63 (neg2 b92)
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b62 : ¬ v 62 := u4x0 (d3963 v h) b66 b63 (neg2 b92)
  have b48 : v 48 := u2x0 (d3931 v h) (neg2 b92)
  have b49 : ¬ v 49 := u3x0 (d3953 v h) b63 (neg2 b92)
  have b12 : ¬ v 12 := u6x0 (d2452 v h) b49 (neg2 b48) (neg2 b92) b66 (neg2 b8)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b61 : v 61 := u4x2 (d2979 v h) b30 b71 b33
  have b35 : v 35 := u5x1 (d3041 v h) b32 b69 b66 (neg2 b92)
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b6 : v 6 := u3x2 (d1862 v h) (neg2 b61) b12
  have b88 : ¬ v 88 := u3x0 h.g7.c1408 (neg2 b70) b31
  have b65 : v 65 := u4x3 h.g5.c988 b31 b33 (neg2 b70)
  have b45 : ¬ v 45 := u6x2 (d2450 v h) (neg2 b6) b49 (neg2 b92) b66 (neg2 b8)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b22 : ¬ v 22 := u4x1 (d3135 v h) (neg2 b89) (neg2 b61) (neg2 b68)
  have b53 : ¬ v 53 := u5x4 (d1495 v h) (neg2 b18) (neg2 b8) b60 b62
  have b39 : ¬ v 39 := u4x0 (d3849 v h) (neg2 b18) b62 (neg2 b8)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b26 : v 26 := u4x1 h.g4.c851 b22 b60 (neg2 b68)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b42 : v 42 := u5x1 (d2396 v h) b39 b66 b72 (neg2 b92)
  have b40 : ¬ v 40 := u9x1 (d1560 v h) b50 (neg2 b26) b80 (neg2 b24) b62 (neg2 b42) b63 b60
  have b36 : ¬ v 36 := u4x2 h.g2.c468 (neg2 b29) (neg2 b35) (neg2 b42)
  exact u4x4 h.g5.c1039 b36 b40 b60 b62

theorem d3966 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 66 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b8 : v 8 := u3x0 (d3962 v h) b63 (neg2 b92)
  have b49 : ¬ v 49 := u3x0 (d3953 v h) b63 (neg2 b92)
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b30 : v 30 := u5x0 (d3965 v h) (neg2 b29) b66 b63 (neg2 b92)
  have b75 : ¬ v 75 := u3x0 (d1712 v h) (neg2 b30) (neg2 b29)
  have b5 : ¬ v 5 := u6x1 (d3964 v h) (neg2 b30) (neg2 b29) b66 b63 (neg2 b92)
  have b46 : v 46 := u5x0 (d3320 v h) b75 (neg2 b92) b49 b66
  have b43 : ¬ v 43 := u3x0 (d1827 v h) (neg2 b46) (neg2 b8)
  have b47 : v 47 := u4x1 h.g6.c1149 b43 b60 b49
  have b65 : ¬ v 65 := u5x0 (d3795 v h) (neg2 b8) (neg2 b46) (neg2 b47) (neg2 b92)
  have b34 : v 34 := u4x2 h.g5.c991 b31 b33 b65
  have b11 : v 11 := u3x1 (d1843 v h) b5 b65
  exact u3x3 (d1781 v h) (neg2 b11) (neg2 b30) (neg2 b34)

theorem d3967 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b62 : ¬ v 62 := u4x0 (d3963 v h) b66 b63 (neg2 b92)
  have b29 : ¬ v 29 := u4x0 (d3966 v h) b66 b63 (neg2 b92)
  exact u4x4 h.g5.c931 b29 b33 b60 b62

theorem d3968 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b8 : v 8 := u3x0 (d3962 v h) b63 (neg2 b92)
  have b66 : v 66 := u3x0 (d3967 v h) b63 (neg2 b92)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b71 : ¬ v 71 := u4x3 h.g5.c932 b29 b33 b60
  have b6 : ¬ v 6 := u5x0 (d3950 v h) (neg2 b62) (neg2 b8) b63 (neg2 b92)
  have b89 : ¬ v 89 := u4x0 (d3819 v h) (neg2 b23) (neg2 b62) (neg2 b68)
  have b61 : ¬ v 61 := u5x0 (d3734 v h) (neg2 b62) (neg2 b66) b6 (neg2 b92)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b30 : v 30 := u4x0 (d2979 v h) b71 b61 b33
  have b5 : ¬ v 5 := u5x0 (d3918 v h) (neg2 b88) (neg2 b66) (neg2 b62) (neg2 b92)
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b24 : ¬ v 24 := u4x1 h.g1.c385 (neg2 b23) (neg2 b30) (neg2 b31)
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  have b27 : v 27 := u4x2 h.g4.c893 b24 b63 (neg2 b68)
  exact u3x3 (d1775 v h) (neg2 b27) (neg2 b11) (neg2 b23)

theorem d3969 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 8 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b63 : v 63 := u2x0 (d3968 v h) (neg2 b92)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b30 : ¬ v 30 := u3x1 (d2061 v h) (neg2 b63) (neg2 b29)
  have b71 : v 71 := u4x1 (d2979 v h) b30 b61 b33
  have b59 : v 59 := u4x2 h.g5.c958 b30 b33 b61
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b64 : v 64 := u4x2 h.g5.c986 b31 b33 (neg2 b71)
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b18 : ¬ v 18 := u4x1 h.g1.c297 (neg2 b15) (neg2 b29) (neg2 b32)
  have b21 : ¬ v 21 := u3x0 (d1806 v h) (neg2 b14) (neg2 b15)
  exact u4x4 h.g4.c810 b18 b66 (neg2 b64) b21

theorem d3970 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b63 : v 63 := u2x0 (d3968 v h) (neg2 b92)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b29 : ¬ v 29 := u3x0 (d3969 v h) b8 (neg2 b92)
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b71 : ¬ v 71 := u4x3 h.g5.c932 b29 b33 b60
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b30 : v 30 := u4x0 h.g5.c961 b33 (neg2 b70) b61
  have b21 : ¬ v 21 := u4x1 h.g1.c305 (neg2 b16) (neg2 b30) (neg2 b35)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b31 : v 31 := u6x2 (d2935 v h) b33 (neg2 b92) (neg2 b63) (neg2 b7) b8
  have b13 : ¬ v 13 := u7x5 (d3459 v h) b71 b69 b61 b33 b66 (neg2 b7)
  have b64 : ¬ v 64 := u4x2 h.g4.c810 b18 b66 b21
  have b5 : ¬ v 5 := u3x1 (d1778 v h) (neg2 b31) (neg2 b30)
  exact u3x3 (d1839 v h) b13 b5 b64

theorem d3971 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b63 : v 63 := u2x0 (d3968 v h) (neg2 b92)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b8 : v 8 := u2x0 (d3970 v h) (neg2 b92)
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b70 : ¬ v 70 := u4x2 h.g5.c988 b31 b33 b65
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d3972 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b63 : v 63 := u2x0 (d3968 v h) (neg2 b92)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b8 : v 8 := u2x0 (d3970 v h) (neg2 b92)
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b89 : ¬ v 89 := u2x0 h.g7.c1412 b65
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b29 : ¬ v 29 := u2x0 (d3971 v h) (neg2 b92)
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b87 : ¬ v 87 := u3x0 (d3880 v h) (neg2 b8) (neg2 b7)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b21 : v 21 := u4x3 h.g4.c819 b18 (neg2 b63) (neg2 b64)
  have b50 : ¬ v 50 := u5x0 (d3882 v h) (neg2 b64) (neg2 b8) b18 (neg2 b63)
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b31 : v 31 := u4x0 h.g5.c988 b33 (neg2 b70) b65
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b53 : v 53 := u6x0 (d3927 v h) (neg2 b31) (neg2 b35) (neg2 b88) (neg2 b63) (neg2 b92)
  have b75 : ¬ v 75 := u2x1 (d2474 v h) (neg2 b63)
  have b45 : ¬ v 45 := u4x2 h.g2.c498 (neg2 b31) (neg2 b35) (neg2 b49)
  have b43 : ¬ v 43 := u4x2 h.g1.c342 (neg2 b15) (neg2 b21) (neg2 b49)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b47 : v 47 := u4x3 (d2033 v h) b43 b60 b76
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b46 : v 46 := u3x2 h.g8.c1443 (neg2 b92) (neg2 b77)
  have b54 : ¬ v 54 := u6x0 (d3924 v h) (neg2 b46) (neg2 b47) (neg2 b49) (neg2 b63) (neg2 b92)
  have b56 : ¬ v 56 := u4x3 h.g3.c585 (neg2 b46) (neg2 b49) (neg2 b53)
  exact u4x4 h.g6.c1257 b50 b54 b60 b56

theorem d3973 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected z)
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b33 : ¬ v 33 := u2x0 (d3890 v h) (neg2 b92)
  have b48 : v 48 := u2x0 (d3931 v h) (neg2 b92)
  have b63 : v 63 := u2x0 (d3968 v h) (neg2 b92)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b8 : v 8 := u2x0 (d3970 v h) (neg2 b92)
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b29 : ¬ v 29 := u2x0 (d3971 v h) (neg2 b92)
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b49 : ¬ v 49 := u2x0 (d3972 v h) (neg2 b92)
  have b11 : ¬ v 11 := u6x0 (d3747 v h) (neg2 b7) (neg2 b48) b49 b66 (neg2 b92)
  have b12 : ¬ v 12 := u6x0 (d2452 v h) b49 (neg2 b48) (neg2 b92) b66 (neg2 b8)
  have b6 : ¬ v 6 := u4x3 (d1740 v h) (neg2 b62) b11 (neg2 b8)
  exact u3x3 (d1861 v h) b12 b65 b6

theorem d3974 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 48 ∨ v 61 ∨ ¬ v 5 ∨ ¬ v 49 ∨ v 78 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b68 : v 68 := u3x0 (d1870 v h) b12 b8
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b45 : ¬ v 45 := u7x1 (d2904 v h) (neg2 b67) b61 (neg2 b68) b63 (neg2 b5) b48
  have b43 : ¬ v 43 := u3x0 (d1830 v h) (neg2 b49) (neg2 b14)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b26 : v 26 := u4x1 h.g4.c881 b23 (neg2 b67) (neg2 b68)
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b88 : ¬ v 88 := u5x2 (d2903 v h) b45 b75 b63 b48
  have b52 : ¬ v 52 := u6x0 (d2292 v h) (neg2 b26) b61 (neg2 b24) (neg2 b5) b59
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  exact u7x7 (d2089 v h) b52 b63 (neg2 b49) (neg2 b46) (neg2 b91) (neg2 b89) b78

theorem d3975 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 61 ∨ ¬ v 5 ∨ ¬ v 49 ∨ ¬ v 29 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b12 : v 12 := u9x0 (d3974 v h) b48 b61 (neg2 b5) (neg2 b49) b78 b66 b8 b63
  have b43 : ¬ v 43 := u6x2 (d2875 v h) (neg2 b29) (neg2 b12) (neg2 b49) b31 b63
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b30 : ¬ v 30 := u5x2 (d2215 v h) (neg2 b12) (neg2 b29) (neg2 b91) b60
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b71 : ¬ v 71 := u4x3 h.g5.c974 b31 b63 b34
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  exact u6x6 (d2732 v h) (neg2 b70) (neg2 b46) (neg2 b91) b31 (neg2 b49) b63

theorem d3976 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 43 ∨ ¬ v 48 ∨ v 61 ∨ ¬ v 49 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  have b44 : v 44 := u4x0 h.g6.c1174 b47 b59 b61
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b13 : ¬ v 13 := u3x1 (d1794 v h) (neg2 b44) (neg2 b49)
  have b11 : ¬ v 11 := u3x1 (d1793 v h) (neg2 b44) (neg2 b48)
  have b7 : ¬ v 7 := u3x1 (d1791 v h) (neg2 b44) (neg2 b46)
  exact u3x3 (d1854 v h) b7 b11 b13

theorem d3977 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 5 ∨ ¬ v 49 ∨ ¬ v 29 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b48 : v 48 := u8x0 (d3975 v h) b61 (neg2 b5) (neg2 b49) (neg2 b29) b66 b8 b63
  have b43 : ¬ v 43 := u5x0 (d3954 v h) (neg2 b29) b8 b63 (neg2 b48)
  have b47 : v 47 := u6x0 (d3976 v h) b43 (neg2 b48) b61 (neg2 b49) b8
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  exact u4x4 h.g5.c975 b31 b63 b34 b35

theorem d3978 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 49 ∨ ¬ v 29 ∨ ¬ v 33 ∨ ¬ v 91 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b43 : ¬ v 43 := u6x2 (d2875 v h) (neg2 b29) (neg2 b12) (neg2 b49) b31 b63
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b30 : ¬ v 30 := u5x2 (d2215 v h) (neg2 b12) (neg2 b29) (neg2 b91) b60
  have b35 : v 35 := u4x3 h.g5.c975 b31 b63 b34
  have b71 : ¬ v 71 := u4x3 h.g5.c974 b31 b63 b34
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b47 : ¬ v 47 := u4x2 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b49)
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  have b46 : ¬ v 46 := u6x1 (d2732 v h) (neg2 b70) (neg2 b91) b31 (neg2 b49) b63
  exact u3x3 h.g8.c1435 (neg2 b91) (neg2 b76) b46

theorem d3979 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 88 ∨ ¬ v 34 ∨ v 75 ∨ v 50 ∨ ¬ v 33 ∨ v 66 ∨ ¬ v 91 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b45 : v 45 := u5x0 (d2903 v h) b75 (neg2 b88) b63 b48
  have b79 : ¬ v 79 := u5x0 (d2182 v h) (neg2 b45) (neg2 b88) (neg2 b91) (neg2 b46)
  have b54 : v 54 := u4x1 (d1672 v h) b50 b79 b60
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b55 : ¬ v 55 := u4x3 h.g3.c523 (neg2 b33) (neg2 b34) (neg2 b54)
  have b53 : v 53 := u4x0 h.g7.c1325 b66 b55 (neg2 b80)
  have b52 : v 52 := u4x0 h.g7.c1298 b63 b55 (neg2 b80)
  exact u4x4 h.g3.c579 (neg2 b45) (neg2 b46) (neg2 b52) (neg2 b53)

theorem d3980 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 34 ∨ v 43 ∨ v 61 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : v 47 := u6x0 (d3976 v h) b43 (neg2 b48) b61 (neg2 b49) b8
  exact u4x4 h.g2.c502 (neg2 b33) (neg2 b34) (neg2 b47) (neg2 b48)

theorem d3981 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 29 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b12 : ¬ v 12 := u6x0 (d3978 v h) (neg2 b49) (neg2 b29) (neg2 b33) (neg2 b91) b63
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  have b43 : ¬ v 43 := u3x0 (d1830 v h) (neg2 b49) (neg2 b14)
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  have b5 : ¬ v 5 := u8x1 (d3977 v h) b61 (neg2 b49) (neg2 b29) (neg2 b33) b66 b8 b63
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b64 : v 64 := u4x2 h.g5.c969 b31 b63 b35
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b48 : ¬ v 48 := u7x0 (d3980 v h) (neg2 b34) b43 b61 (neg2 b49) (neg2 b33) b8
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b88 : ¬ v 88 := u9x1 (d3979 v h) b48 (neg2 b34) b75 b50 (neg2 b33) b66 (neg2 b91) b63
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b19 : v 19 := u6x1 (d3037 v h) b35 b31 (neg2 b89) (neg2 b65) b63
  have b47 : v 47 := u4x1 h.g6.c1153 b43 b48 b62
  exact u4x4 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b46) (neg2 b47)

theorem d3982 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 61 ∨ ¬ v 5 ∨ ¬ v 29 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b49 : ¬ v 49 := u6x0 (d3981 v h) (neg2 b29) (neg2 b33) b66 b8 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b68 : ¬ v 68 := u7x3 (d2904 v h) (neg2 b67) (neg2 b45) b61 b63 (neg2 b5) b48
  have b44 : ¬ v 44 := u3x0 (d1790 v h) (neg2 b5) (neg2 b45)
  have b12 : v 12 := u3x1 (d1870 v h) b68 b8
  have b47 : v 47 := u4x1 h.g6.c1182 b44 b48 b49
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b32 : ¬ v 32 := u4x0 h.g2.c499 (neg2 b33) (neg2 b46) (neg2 b47)
  exact u4x4 h.g5.c1000 b32 b66 b34 b68

theorem d3983 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 5 ∨ ¬ v 29 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b49 : ¬ v 49 := u6x0 (d3981 v h) (neg2 b29) (neg2 b33) b66 b8 b63
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b48 : v 48 := u8x0 (d3982 v h) b61 (neg2 b5) (neg2 b29) (neg2 b33) b66 b8 b63
  have b43 : ¬ v 43 := u5x0 (d3954 v h) (neg2 b29) b8 b63 (neg2 b48)
  have b47 : v 47 := u4x1 h.g6.c1149 b43 b60 b49
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b35 : v 35 := u4x3 h.g5.c975 b31 b63 b34
  have b71 : ¬ v 71 := u4x3 h.g5.c974 b31 b63 b34
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b30 : ¬ v 30 := u5x2 (d2215 v h) (neg2 b12) (neg2 b29) (neg2 b91) b60
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b88 : ¬ v 88 := u5x2 (d3350 v h) b31 b34 b69 b63
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b54 : ¬ v 54 := u7x1 (d2011 v h) (neg2 b47) (neg2 b33) (neg2 b89) (neg2 b35) b63 (neg2 b29)
  have b52 : v 52 := u7x0 (d2872 v h) b78 (neg2 b32) (neg2 b35) (neg2 b91) (neg2 b89) b63
  have b51 : v 51 := u4x0 h.g6.c1282 b54 b59 b61
  exact u3x3 (d1796 v h) (neg2 b5) (neg2 b52) (neg2 b51)

theorem d3984 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 11 ∨ ¬ v 89 ∨ ¬ v 5 ∨ v 49 ∨ v 66 ∨ v 59 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : ¬ v 7 := u6x3 (d2608 v h) b48 b49 b63 (neg2 b5) b66
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b68 : v 68 := u3x0 (d1852 v h) b11 b7
  exact u6x6 (d2679 v h) (neg2 b68) (neg2 b45) b49 (neg2 b89) b59 (neg2 b5)

theorem d3985 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 29 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b49 : ¬ v 49 := u6x0 (d3981 v h) (neg2 b29) (neg2 b33) b66 b8 b63
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b61 : v 61 := u7x0 (d3983 v h) (neg2 b5) (neg2 b29) (neg2 b33) b66 b8 b63
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b30 : ¬ v 30 := u5x2 (d2215 v h) (neg2 b12) (neg2 b29) (neg2 b91) b60
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b88 : ¬ v 88 := u5x2 (d3350 v h) b31 b34 b69 b63
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b6 : v 6 := u3x2 h.g7.c1414 (neg2 b89) (neg2 b61)
  have b11 : ¬ v 11 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b12)
  have b48 : v 48 := u8x0 (d3984 v h) b11 (neg2 b89) (neg2 b5) b49 b66 b59 b63
  have b43 : ¬ v 43 := u5x0 (d3954 v h) (neg2 b29) b8 b63 (neg2 b48)
  have b45 : ¬ v 45 := u4x2 h.g1.c245 (neg2 b6) (neg2 b12) (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  exact u5x5 (d2007 v h) b45 b75 b49 (neg2 b89) b63

theorem d3986 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 48 ∨ ¬ v 29 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b49 : ¬ v 49 := u6x0 (d3981 v h) (neg2 b29) (neg2 b33) b66 b8 b63
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b5 : ¬ v 5 := u6x0 (d3985 v h) (neg2 b29) (neg2 b33) b66 b8 b63
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b12 : ¬ v 12 := u3x1 (d1817 v h) (neg2 b34) (neg2 b29)
  have b88 : ¬ v 88 := u9x1 (d3979 v h) b48 (neg2 b34) b75 b50 (neg2 b33) b66 (neg2 b91) b63
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b19 : v 19 := u6x1 (d3037 v h) b35 b31 (neg2 b89) (neg2 b65) b63
  have b64 : v 64 := u5x2 (d2581 v h) (neg2 b29) (neg2 b89) b63 (neg2 b14)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b47 : ¬ v 47 := u4x3 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b46)
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  exact u7x7 (d3031 v h) b35 b31 (neg2 b44) b47 (neg2 b89) b5 b63

theorem d3987 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 29 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b49 : ¬ v 49 := u6x0 (d3981 v h) (neg2 b29) (neg2 b33) b66 b8 b63
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b34 : ¬ v 34 := u7x0 (d3986 v h) b48 (neg2 b29) (neg2 b33) b66 b8 b63
  have b35 : v 35 := u4x3 h.g5.c975 b31 b63 b34
  have b71 : ¬ v 71 := u4x3 h.g5.c974 b31 b63 b34
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b30 : ¬ v 30 := u5x2 (d2215 v h) (neg2 b12) (neg2 b29) (neg2 b91) b60
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b47 : ¬ v 47 := u4x3 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b46)
  have b43 : ¬ v 43 := u4x2 h.g2.c486 (neg2 b29) (neg2 b32) (neg2 b46)
  exact u4x4 h.g6.c1149 b43 b47 b60 b49

theorem d3988 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b49 : ¬ v 49 := u6x0 (d3981 v h) (neg2 b29) (neg2 b33) b66 b8 b63
  have b5 : ¬ v 5 := u6x0 (d3985 v h) (neg2 b29) (neg2 b33) b66 b8 b63
  have b48 : v 48 := u6x0 (d3987 v h) (neg2 b29) (neg2 b33) b66 b8 b63
  have b43 : ¬ v 43 := u5x0 (d3954 v h) (neg2 b29) b8 b63 (neg2 b48)
  have b47 : v 47 := u4x1 h.g6.c1149 b43 b60 b49
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b35 : v 35 := u4x3 h.g5.c975 b31 b63 b34
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b30 : ¬ v 30 := u5x2 (d2215 v h) (neg2 b12) (neg2 b29) (neg2 b91) b60
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b88 : ¬ v 88 := u5x2 (d3350 v h) b31 b34 b69 b63
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b54 : ¬ v 54 := u7x1 (d2011 v h) (neg2 b47) (neg2 b33) (neg2 b89) (neg2 b35) b63 (neg2 b29)
  exact u4x4 h.g6.c1255 b50 b54 b60 b62

theorem d3989 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 61 ∨ ¬ v 34 ∨ ¬ v 5 ∨ v 48 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b45 : ¬ v 45 := u6x4 (d2129 v h) (neg2 b5) (neg2 b24) b48 (neg2 b67) b61
  have b26 : v 26 := u4x1 h.g4.c880 b23 (neg2 b67) b61
  have b75 : v 75 := u5x1 (d2903 v h) b45 (neg2 b88) b63 b48
  have b52 : ¬ v 52 := u6x0 (d2292 v h) (neg2 b26) b61 (neg2 b24) (neg2 b5) b59
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b79 : ¬ v 79 := u3x1 h.g7.c1411 (neg2 b88) b52
  have b55 : v 55 := u5x2 (d1990 v h) b52 (neg2 b88) b63 b78
  have b12 : v 12 := u9x0 (d3974 v h) b48 b61 (neg2 b5) (neg2 b49) b78 b66 b8 b63
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b50 : ¬ v 50 := u3x2 (d1835 v h) (neg2 b55) (neg2 b12)
  have b54 : ¬ v 54 := u4x2 h.g3.c523 (neg2 b33) (neg2 b34) (neg2 b55)
  exact u4x4 h.g6.c1256 b50 b54 b60 (neg2 b80)

theorem d3990 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 34 ∨ ¬ v 5 ∨ v 48 ∨ v 31 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b29 : ¬ v 29 := u5x0 (d3988 v h) (neg2 b33) b66 b8 b63
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u10x0 (d3989 v h) b61 (neg2 b34) (neg2 b5) b48 (neg2 b49) (neg2 b33) b66 b8 b63
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b46 : ¬ v 46 := u7x1 (d3402 v h) b31 (neg2 b89) (neg2 b91) (neg2 b49) b69 b63
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b68 : v 68 := u4x3 h.g6.c1216 b46 b66 b48
  have b75 : v 75 := u5x2 (d2163 v h) b46 (neg2 b91) b48 b66
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  have b52 : v 52 := u7x0 (d2872 v h) b78 (neg2 b32) (neg2 b35) (neg2 b91) (neg2 b89) b63
  exact u6x6 (d2292 v h) (neg2 b52) (neg2 b26) b61 (neg2 b24) (neg2 b5) b59

theorem d3991 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 55 ∨ ¬ v 45 ∨ ¬ v 46 ∨ v 66 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b53 : v 53 := u4x0 h.g7.c1326 b66 b55 b56
  have b52 : v 52 := u4x0 h.g7.c1299 b63 b55 b56
  exact u4x4 h.g3.c579 (neg2 b45) (neg2 b46) (neg2 b52) (neg2 b53)

theorem d3993 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 19 ∨ v 42 ∨ ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 33 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b39 : ¬ v 39 := u4x2 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b40)
  have b41 : ¬ v 41 := u4x3 h.g2.c481 (neg2 b33) (neg2 b34) (neg2 b40)
  exact u4x4 h.g6.c1110 b39 b66 b41 b42

theorem d3994 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 42 ∨ ¬ v 51 ∨ ¬ v 50 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b36 : v 36 := u4x0 h.g5.c1041 b40 b60 b42
  have b37 : v 37 := u4x0 h.g5.c1068 b40 b59 b42
  exact u4x4 h.g3.c547 (neg2 b36) (neg2 b37) (neg2 b50) (neg2 b51)

theorem d3995 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 51 ∨ ¬ v 26 ∨ ¬ v 50 ∨ ¬ v 24 ∨ ¬ v 34 ∨ ¬ v 33 ∨ v 59 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b40 : v 40 := u5x0 (d3994 v h) b42 (neg2 b51) (neg2 b50) b59
  have b38 : ¬ v 38 := u4x2 h.g2.c412 (neg2 b24) (neg2 b26) (neg2 b40)
  have b41 : ¬ v 41 := u4x3 h.g2.c481 (neg2 b33) (neg2 b34) (neg2 b40)
  exact u4x4 h.g5.c1083 b38 b63 b41 b42

theorem d3996 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 23 ∨ ¬ v 88 ∨ ¬ v 12 ∨ ¬ v 34 ∨ v 48 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b50 : v 50 := u9x4 (d3979 v h) b48 (neg2 b88) (neg2 b34) b75 (neg2 b33) b66 (neg2 b91) b63
  have b45 : v 45 := u5x0 (d2903 v h) b75 (neg2 b88) b63 b48
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b28 : ¬ v 28 := u4x1 h.g2.c435 (neg2 b24) (neg2 b45) (neg2 b49)
  have b26 : v 26 := u4x1 h.g4.c882 b23 (neg2 b67) b28
  have b56 : v 56 := u6x0 (d3991 v h) b55 (neg2 b45) (neg2 b46) b66 b63
  have b52 : ¬ v 52 := u4x2 h.g3.c582 (neg2 b45) (neg2 b49) (neg2 b56)
  have b78 : v 78 := u5x4 (d1990 v h) b52 (neg2 b88) b55 b63
  have b51 : v 51 := u2x1 (d1884 v h) (neg2 b78)
  have b42 : v 42 := u9x0 (d3995 v h) (neg2 b51) (neg2 b26) (neg2 b50) (neg2 b24) (neg2 b34) (neg2 b33) b59 b63
  have b39 : ¬ v 39 := u4x0 h.g3.c543 (neg2 b42) (neg2 b46) (neg2 b49)
  have b74 : v 74 := u7x6 (d1553 v h) (neg2 b42) (neg2 b56) (neg2 b88) (neg2 b50) (neg2 b45) (neg2 b49)
  have b36 : ¬ v 36 := u4x0 h.g3.c552 (neg2 b42) (neg2 b50) (neg2 b56)
  have b41 : v 41 := u4x2 h.g6.c1109 b39 b66 (neg2 b74)
  have b40 : v 40 := u4x1 h.g5.c1040 b36 b60 (neg2 b74)
  exact u4x4 h.g2.c481 (neg2 b33) (neg2 b34) (neg2 b40) (neg2 b41)

theorem d3997 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 50 ∨ v 78 ∨ ¬ v 88 ∨ ¬ v 34 ∨ ¬ v 33 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b79 : ¬ v 79 := u3x1 h.g7.c1411 (neg2 b88) b52
  have b55 : v 55 := u5x2 (d1990 v h) b52 (neg2 b88) b63 b78
  have b54 : v 54 := u4x1 (d1672 v h) b50 b79 b60
  exact u4x4 h.g3.c523 (neg2 b33) (neg2 b34) (neg2 b54) (neg2 b55)

theorem d3998 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 53 ∨ ¬ v 56 ∨ ¬ v 75 ∨ ¬ v 34 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b37 : ¬ v 37 := u4x0 h.g3.c536 (neg2 b42) (neg2 b44) (neg2 b49)
  have b39 : ¬ v 39 := u4x0 h.g3.c564 (neg2 b42) (neg2 b53) (neg2 b56)
  have b73 : ¬ v 73 := u3x1 h.g8.c1434 (neg2 b91) b39
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b41 : v 41 := u4x2 h.g6.c1109 b39 b66 (neg2 b74)
  have b40 : v 40 := u4x1 h.g5.c1067 b37 b59 (neg2 b74)
  exact u4x4 h.g2.c481 (neg2 b33) (neg2 b34) (neg2 b40) (neg2 b41)

theorem d3999 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 19 ∨ ¬ v 75 ∨ ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 33 ∨ v 66 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b40 : ¬ v 40 := u7x0 (d3993 v h) (neg2 b19) b42 (neg2 b18) (neg2 b34) (neg2 b33) b66
  have b36 : v 36 := u4x0 h.g5.c1041 b40 b60 b42
  have b37 : v 37 := u4x0 h.g5.c1068 b40 b59 b42
  exact u3x3 (d1574 v h) (neg2 b75) (neg2 b37) (neg2 b36)

theorem d4000 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 50 ∨ ¬ v 42 ∨ ¬ v 75 ∨ ¬ v 34 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b79 : v 79 := u4x2 (d1672 v h) b50 b54 b60
  have b56 : v 56 := u4x3 h.g6.c1257 b50 b54 b60
  have b53 : v 53 := u3x2 h.g8.c1436 (neg2 b91) (neg2 b79)
  exact u9x9 (d3998 v h) (neg2 b42) (neg2 b53) (neg2 b56) (neg2 b75) (neg2 b34) (neg2 b49) (neg2 b33) b66 b8

theorem d4001 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 65 ∨ ¬ v 75 ∨ ¬ v 88 ∨ ¬ v 64 ∨ ¬ v 34 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b42 : v 42 := u8x0 (d3999 v h) (neg2 b19) (neg2 b75) (neg2 b18) (neg2 b34) (neg2 b33) b66 b59
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b52 : v 52 := u7x0 (d3997 v h) b50 b78 (neg2 b88) (neg2 b34) (neg2 b33) b63
  have b54 : v 54 := u9x0 (d4000 v h) b50 (neg2 b42) (neg2 b75) (neg2 b34) (neg2 b49) (neg2 b33) b66 b8
  have b55 : ¬ v 55 := u4x3 h.g3.c523 (neg2 b33) (neg2 b34) (neg2 b54)
  have b26 : ¬ v 26 := u4x1 h.g2.c454 (neg2 b24) (neg2 b52) (neg2 b54)
  have b56 : v 56 := u7x3 (d1905 v h) b66 (neg2 b19) (neg2 b64) (neg2 b65) b55 (neg2 b54)
  have b28 : v 28 := u4x0 (d2547 v h) b26 (neg2 b67) (neg2 b75)
  exact u4x4 h.g2.c456 (neg2 b24) (neg2 b28) (neg2 b52) (neg2 b56)

theorem d4002 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 34 ∨ ¬ v 5 ∨ v 48 ∨ v 31 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b61 : v 61 := u10x0 (d3990 v h) (neg2 b34) (neg2 b5) b48 b31 (neg2 b49) (neg2 b33) b66 b8 b63
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b29 : ¬ v 29 := u5x0 (d3988 v h) (neg2 b33) b66 b8 b63
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b64 : v 64 := u4x2 h.g5.c969 b31 b63 b35
  have b89 : ¬ v 89 := u5x1 (d1998 v h) b31 b35 b69 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b75 : v 75 := u11x0 (d3996 v h) b23 (neg2 b88) (neg2 b12) (neg2 b34) b48 (neg2 b49) (neg2 b33) b66 b8 b63
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b45 : ¬ v 45 := u2x0 (d2531 v h) (neg2 b75)
  have b65 : v 65 := u4x3 h.g6.c1198 b45 (neg2 b75) b48
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b50 : v 50 := u11x0 (d4001 v h) (neg2 b65) (neg2 b75) (neg2 b88) (neg2 b64) (neg2 b34) (neg2 b49) (neg2 b33) b66 b8 b63
  have b56 : ¬ v 56 := u4x3 h.g3.c573 (neg2 b43) (neg2 b49) (neg2 b50)
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b54 : v 54 := u5x1 (d2549 v h) b56 b59 b60 (neg2 b75)
  exact u7x7 (d1905 v h) b66 (neg2 b19) (neg2 b64) b56 (neg2 b65) b55 (neg2 b54)

theorem d4003 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 34 ∨ ¬ v 5 ∨ v 48 ∨ v 31 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b35 : v 35 := u10x0 (d4002 v h) (neg2 b34) (neg2 b5) b48 b31 (neg2 b49) (neg2 b33) b66 b8 b63
  have b47 : ¬ v 47 := u4x2 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b49)
  have b61 : v 61 := u10x0 (d3990 v h) (neg2 b34) (neg2 b5) b48 b31 (neg2 b49) (neg2 b33) b66 b8 b63
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b29 : ¬ v 29 := u5x0 (d3988 v h) (neg2 b33) b66 b8 b63
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b6 : v 6 := u3x2 h.g7.c1414 (neg2 b89) (neg2 b61)
  have b46 : ¬ v 46 := u7x1 (d3402 v h) b31 (neg2 b89) (neg2 b91) (neg2 b49) b69 b63
  have b7 : ¬ v 7 := u11x7 (d2862 v h) (neg2 b89) b66 (neg2 b33) (neg2 b49) b31 b63 b47 (neg2 b5) b8 b48
  have b11 : ¬ v 11 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b12)
  have b75 : v 75 := u5x2 (d2163 v h) b46 (neg2 b91) b48 b66
  have b13 : v 13 := u3x2 (d1854 v h) b7 b11
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  exact u3x3 (d1794 v h) (neg2 b44) (neg2 b13) (neg2 b49)

theorem d4004 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 5 ∨ v 48 ∨ v 31 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b61 : v 61 := u10x0 (d3990 v h) (neg2 b34) (neg2 b5) b48 b31 (neg2 b49) (neg2 b33) b66 b8 b63
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b89 : ¬ v 89 := u10x0 (d4003 v h) (neg2 b34) (neg2 b5) b48 b31 (neg2 b49) (neg2 b33) b66 b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b75 : v 75 := u11x0 (d3996 v h) b23 (neg2 b88) (neg2 b12) (neg2 b34) b48 (neg2 b49) (neg2 b33) b66 b8 b63
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b45 : ¬ v 45 := u2x0 (d2531 v h) (neg2 b75)
  have b65 : v 65 := u4x3 h.g6.c1198 b45 (neg2 b75) b48
  have b50 : v 50 := u11x0 (d4001 v h) (neg2 b65) (neg2 b75) (neg2 b88) (neg2 b64) (neg2 b34) (neg2 b49) (neg2 b33) b66 b8 b63
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b56 : ¬ v 56 := u4x3 h.g3.c573 (neg2 b43) (neg2 b49) (neg2 b50)
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b54 : v 54 := u5x1 (d2549 v h) b56 b59 b60 (neg2 b75)
  exact u7x7 (d1905 v h) b66 (neg2 b19) (neg2 b64) b56 (neg2 b65) b55 (neg2 b54)

theorem d4005 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 48 ∨ v 31 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b29 : ¬ v 29 := u5x0 (d3988 v h) (neg2 b33) b66 b8 b63
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b34 : ¬ v 34 := u9x0 (d4004 v h) (neg2 b5) b48 b31 (neg2 b49) (neg2 b33) b66 b8 b63
  have b35 : v 35 := u4x3 h.g5.c975 b31 b63 b34
  have b71 : ¬ v 71 := u4x3 h.g5.c974 b31 b63 b34
  have b88 : ¬ v 88 := u5x2 (d3350 v h) b31 b34 b69 b63
  have b47 : ¬ v 47 := u4x2 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b49)
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b46 : ¬ v 46 := u6x1 (d2732 v h) (neg2 b70) (neg2 b91) b31 (neg2 b49) b63
  have b7 : ¬ v 7 := u11x7 (d2862 v h) (neg2 b89) b66 (neg2 b33) (neg2 b49) b31 b63 b47 (neg2 b5) b8 b48
  have b68 : v 68 := u4x3 h.g6.c1216 b46 b66 b48
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b75 : v 75 := u5x2 (d2163 v h) b46 (neg2 b91) b48 b66
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  have b43 : v 43 := u4x0 (d2033 v h) b60 b76 b47
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b13 : ¬ v 13 := u3x1 (d1794 v h) (neg2 b44) (neg2 b49)
  have b52 : v 52 := u7x0 (d2872 v h) b78 (neg2 b32) (neg2 b35) (neg2 b91) (neg2 b89) b63
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b11 : v 11 := u3x1 (d1854 v h) b7 b13
  have b61 : v 61 := u6x2 (d2292 v h) (neg2 b52) (neg2 b26) (neg2 b24) (neg2 b5) b59
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b11) (neg2 b12)
  exact u3x3 h.g7.c1414 (neg2 b89) (neg2 b61) b6

theorem d4006 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 34 ∨ v 48 ∨ v 31 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b5 : ¬ v 5 := u8x0 (d4005 v h) b48 b31 (neg2 b49) (neg2 b33) b66 b8 b63
  have b29 : ¬ v 29 := u5x0 (d3988 v h) (neg2 b33) b66 b8 b63
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b46 : ¬ v 46 := u7x1 (d3402 v h) b31 (neg2 b89) (neg2 b91) (neg2 b49) b69 b63
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b68 : v 68 := u4x3 h.g6.c1216 b46 b66 b48
  have b75 : v 75 := u5x2 (d2163 v h) b46 (neg2 b91) b48 b66
  have b43 : v 43 := u7x5 (d2666 v h) b62 b48 b29 (neg2 b70) (neg2 b35) (neg2 b49)
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  have b40 : ¬ v 40 := u7x0 (d2315 v h) (neg2 b26) (neg2 b35) b63 (neg2 b24) (neg2 b34) (neg2 b33)
  have b36 : v 36 := u4x0 h.g5.c1039 b40 b60 b62
  have b37 : ¬ v 37 := u3x1 (d1574 v h) (neg2 b75) (neg2 b36)
  have b42 : ¬ v 42 := u4x1 h.g3.c531 (neg2 b36) (neg2 b43) (neg2 b49)
  exact u4x4 h.g5.c1068 b37 b40 b59 b42

theorem d4007 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 45 ∨ ¬ v 50 ∨ ¬ v 46 ∨ ¬ v 24 ∨ ¬ v 64 ∨ ¬ v 34 ∨ v 5 ∨ v 48 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b28 : ¬ v 28 := u4x1 h.g2.c435 (neg2 b24) (neg2 b45) (neg2 b49)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  have b43 : ¬ v 43 := u3x0 (d1830 v h) (neg2 b49) (neg2 b14)
  have b6 : ¬ v 6 := u4x0 h.g1.c246 (neg2 b14) (neg2 b45) (neg2 b49)
  have b56 : ¬ v 56 := u3x0 (d1836 v h) (neg2 b14) (neg2 b50)
  have b65 : v 65 := u3x1 (d1861 v h) b12 b6
  have b55 : v 55 := u6x1 (d3991 v h) b56 (neg2 b45) (neg2 b46) b66 b63
  have b54 : ¬ v 54 := u4x2 h.g3.c523 (neg2 b33) (neg2 b34) (neg2 b55)
  have b51 : v 51 := u4x0 h.g6.c1282 b54 b59 b61
  have b11 : ¬ v 11 := u3x1 (d1799 v h) (neg2 b51) (neg2 b55)
  have b62 : ¬ v 62 := u3x0 (d1844 v h) b5 b11
  have b47 : v 47 := u4x1 h.g6.c1153 b43 b48 b62
  have b19 : ¬ v 19 := u4x1 h.g1.c352 (neg2 b18) (neg2 b46) (neg2 b47)
  have b26 : ¬ v 26 := u4x1 h.g2.c433 (neg2 b24) (neg2 b45) (neg2 b47)
  have b15 : v 15 := u6x1 (d2106 v h) b19 b59 (neg2 b91) (neg2 b18) (neg2 b65)
  have b16 : v 16 := u4x0 h.g4.c800 b19 (neg2 b64) (neg2 b65)
  exact u5x5 (d2360 v h) (neg2 b67) b26 b28 (neg2 b15) (neg2 b16)

theorem d4008 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 88 ∨ ¬ v 34 ∨ v 5 ∨ v 48 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b50 : v 50 := u9x4 (d3979 v h) b48 (neg2 b88) (neg2 b34) b75 (neg2 b33) b66 (neg2 b91) b63
  have b45 : v 45 := u5x0 (d2903 v h) b75 (neg2 b88) b63 b48
  have b12 : v 12 := u14x0 (d4007 v h) (neg2 b45) (neg2 b50) (neg2 b46) (neg2 b24) (neg2 b64) (neg2 b34) b5 b48 (neg2 b49) (neg2 b33) b66 b8 b63
  have b23 : v 23 := u11x1 (d3996 v h) b75 (neg2 b88) (neg2 b12) (neg2 b34) b48 (neg2 b49) (neg2 b33) b66 b8 b63
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b56 : v 56 := u6x0 (d3991 v h) b55 (neg2 b45) (neg2 b46) b66 b63
  have b53 : ¬ v 53 := u4x2 h.g3.c585 (neg2 b46) (neg2 b49) (neg2 b56)
  have b52 : ¬ v 52 := u4x2 h.g3.c582 (neg2 b45) (neg2 b49) (neg2 b56)
  have b68 : v 68 := u4x3 h.g7.c1324 b53 b66 b55
  have b78 : v 78 := u5x4 (d1990 v h) b52 (neg2 b88) b55 b63
  have b51 : v 51 := u2x1 (d1884 v h) (neg2 b78)
  have b22 : ¬ v 22 := u4x0 h.g2.c442 (neg2 b23) (neg2 b50) (neg2 b51)
  have b26 : v 26 := u4x1 h.g4.c851 b22 b60 (neg2 b68)
  have b42 : v 42 := u9x0 (d3995 v h) (neg2 b51) (neg2 b26) (neg2 b50) (neg2 b24) (neg2 b34) (neg2 b33) b59 b63
  have b74 : v 74 := u7x6 (d1553 v h) (neg2 b42) (neg2 b56) (neg2 b88) (neg2 b50) (neg2 b45) (neg2 b49)
  have b36 : ¬ v 36 := u4x0 h.g3.c552 (neg2 b42) (neg2 b50) (neg2 b56)
  have b39 : ¬ v 39 := u4x0 h.g3.c543 (neg2 b42) (neg2 b46) (neg2 b49)
  have b41 : v 41 := u4x2 h.g6.c1109 b39 b66 (neg2 b74)
  have b40 : v 40 := u4x1 h.g5.c1040 b36 b60 (neg2 b74)
  exact u4x4 h.g2.c481 (neg2 b33) (neg2 b34) (neg2 b40) (neg2 b41)

theorem d4009 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 48 ∨ v 31 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b5 : ¬ v 5 := u8x0 (d4005 v h) b48 b31 (neg2 b49) (neg2 b33) b66 b8 b63
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u9x0 (d4006 v h) (neg2 b34) b48 b31 (neg2 b49) (neg2 b33) b66 b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b75 : v 75 := u10x0 (d4008 v h) (neg2 b88) (neg2 b34) b5 b48 (neg2 b49) (neg2 b33) b66 b8 b63
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b45 : ¬ v 45 := u2x0 (d2531 v h) (neg2 b75)
  have b65 : v 65 := u4x3 h.g6.c1198 b45 (neg2 b75) b48
  have b50 : v 50 := u11x0 (d4001 v h) (neg2 b65) (neg2 b75) (neg2 b88) (neg2 b64) (neg2 b34) (neg2 b49) (neg2 b33) b66 b8 b63
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b56 : ¬ v 56 := u4x3 h.g3.c573 (neg2 b43) (neg2 b49) (neg2 b50)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b54 : v 54 := u5x1 (d2549 v h) b56 b59 b60 (neg2 b75)
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  exact u7x7 (d1905 v h) b66 (neg2 b19) (neg2 b64) b56 (neg2 b65) b55 (neg2 b54)

theorem d4010 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 31 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b29 : ¬ v 29 := u5x0 (d3988 v h) (neg2 b33) b66 b8 b63
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b5 : ¬ v 5 := u8x0 (d4005 v h) b48 b31 (neg2 b49) (neg2 b33) b66 b8 b63
  have b34 : ¬ v 34 := u8x0 (d4009 v h) b48 b31 (neg2 b49) (neg2 b33) b66 b8 b63
  have b35 : v 35 := u4x3 h.g5.c975 b31 b63 b34
  have b65 : v 65 := u4x3 h.g5.c973 b31 b63 b34
  have b71 : ¬ v 71 := u4x3 h.g5.c974 b31 b63 b34
  have b88 : ¬ v 88 := u5x2 (d3350 v h) b31 b34 b69 b63
  have b47 : ¬ v 47 := u4x2 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b49)
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b46 : ¬ v 46 := u6x1 (d2732 v h) (neg2 b70) (neg2 b91) b31 (neg2 b49) b63
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b75 : v 75 := u5x2 (d2163 v h) b46 (neg2 b91) b48 b66
  have b43 : v 43 := u4x0 h.g6.c1153 b47 b48 b62
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b13 : ¬ v 13 := u3x1 (d1794 v h) (neg2 b44) (neg2 b49)
  have b64 : v 64 := u3x2 (d1839 v h) b13 b5
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  exact u4x4 h.g1.c310 (neg2 b18) (neg2 b19) (neg2 b32) (neg2 b33)

theorem d4012 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 52 ∨ ¬ v 88 ∨ ¬ v 34 ∨ ¬ v 33 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  exact u7x7 (d3997 v h) b52 b50 b78 (neg2 b88) (neg2 b34) (neg2 b33) b63

theorem d4013 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 31 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b48 : v 48 := u7x0 (d4010 v h) b31 (neg2 b49) (neg2 b33) b66 b8 b63
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b29 : ¬ v 29 := u5x0 (d3988 v h) (neg2 b33) b66 b8 b63
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b35 : ¬ v 35 := u4x1 h.g2.c504 (neg2 b34) (neg2 b48) (neg2 b49)
  have b61 : v 61 := u7x3 (d3980 v h) (neg2 b48) (neg2 b34) b43 (neg2 b49) (neg2 b33) b8
  have b47 : ¬ v 47 := u4x2 h.g2.c502 (neg2 b33) (neg2 b34) (neg2 b48)
  have b89 : ¬ v 89 := u5x1 (d1998 v h) b31 b35 b69 b63
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b45 : v 45 := u3x2 h.g7.c1410 (neg2 b88) (neg2 b76)
  have b52 : ¬ v 52 := u6x0 (d3582 v h) (neg2 b45) (neg2 b46) b66 (neg2 b49) (neg2 b48)
  have b39 : ¬ v 39 := u6x0 (d3592 v h) (neg2 b45) (neg2 b46) (neg2 b49) b63 (neg2 b48)
  have b73 : ¬ v 73 := u3x1 h.g8.c1434 (neg2 b91) b39
  have b50 : v 50 := u6x0 (d4012 v h) b52 (neg2 b88) (neg2 b34) (neg2 b33) b63
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b78 : v 78 := u5x4 (d1990 v h) b52 (neg2 b88) b55 b63
  have b51 : v 51 := u2x1 (d1884 v h) (neg2 b78)
  have b72 : ¬ v 72 := u2x1 (d1616 v h) (neg2 b78)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b41 : v 41 := u4x2 h.g6.c1109 b39 b66 (neg2 b74)
  have b42 : ¬ v 42 := u4x1 h.g3.c546 (neg2 b41) (neg2 b48) (neg2 b49)
  have b40 : ¬ v 40 := u4x2 h.g2.c481 (neg2 b33) (neg2 b34) (neg2 b41)
  exact u5x5 (d3994 v h) b40 b42 (neg2 b51) (neg2 b50) b59

theorem d4014 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b29 : ¬ v 29 := u5x0 (d3988 v h) (neg2 b33) b66 b8 b63
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b48 : v 48 := u7x0 (d4010 v h) b31 (neg2 b49) (neg2 b33) b66 b8 b63
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b34 : ¬ v 34 := u7x0 (d4013 v h) b31 (neg2 b49) (neg2 b33) b66 b8 b63
  have b35 : v 35 := u4x3 h.g5.c975 b31 b63 b34
  have b71 : ¬ v 71 := u4x3 h.g5.c974 b31 b63 b34
  have b47 : ¬ v 47 := u4x2 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b49)
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  have b46 : ¬ v 46 := u6x1 (d2732 v h) (neg2 b70) (neg2 b91) b31 (neg2 b49) b63
  exact u3x3 h.g8.c1435 (neg2 b91) (neg2 b76) b46

theorem d4015 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 5 ∨ ¬ v 31 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b68 : v 68 := u3x0 (d1870 v h) b12 b8
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  exact u5x5 (d2638 v h) (neg2 b31) (neg2 b24) b59 (neg2 b5) b61

theorem d4016 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 89 ∨ ¬ v 34 ∨ ¬ v 46 ∨ v 48 ∨ ¬ v 31 ∨ ¬ v 33 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b11 : ¬ v 11 := u4x1 h.g0.c77 (neg2 b5) (neg2 b31) (neg2 b34)
  have b74 : ¬ v 74 := u6x0 (d2887 v h) (neg2 b89) (neg2 b33) b59 (neg2 b31) (neg2 b5)
  have b12 : v 12 := u5x0 (d4015 v h) (neg2 b5) (neg2 b31) b8 b63
  have b6 : ¬ v 6 := u4x0 h.g0.c203 (neg2 b12) (neg2 b31) (neg2 b34)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b24 : ¬ v 24 := u5x1 (d2638 v h) (neg2 b31) b59 (neg2 b5) b61
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b7 : v 7 := u3x2 (d1852 v h) b68 b11
  have b47 : v 47 := u5x0 (d3182 v h) b68 (neg2 b7) b61 b48
  exact u10x10 (d2918 v h) b61 (neg2 b46) b74 (neg2 b31) (neg2 b91) b63 (neg2 b47) (neg2 b7) (neg2 b5) b8

theorem d4017 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 47 ∨ v 62 ∨ ¬ v 89 ∨ ¬ v 49 ∨ v 69 ∨ ¬ v 33 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  exact u8x8 (d3185 v h) (neg2 b49) (neg2 b54) (neg2 b47) (neg2 b89) b69 b78 (neg2 b33) b63

theorem d4018 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 62 ∨ ¬ v 89 ∨ ¬ v 46 ∨ v 48 ∨ ¬ v 31 ∨ ¬ v 49 ∨ v 69 ∨ ¬ v 33 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b68 : v 68 := u3x0 (d1870 v h) b12 b8
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b43 : ¬ v 43 := u3x0 (d1830 v h) (neg2 b49) (neg2 b14)
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b47 : v 47 := u4x1 h.g6.c1153 b43 b48 b62
  have b23 : v 23 := u4x0 h.g4.c878 b26 b59 (neg2 b68)
  have b22 : v 22 := u4x0 h.g4.c853 b26 (neg2 b67) b62
  have b50 : v 50 := u8x0 (d4017 v h) (neg2 b47) b62 (neg2 b89) (neg2 b49) b69 (neg2 b33) b63
  have b52 : ¬ v 52 := u4x3 h.g2.c443 (neg2 b22) (neg2 b24) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g2.c442 (neg2 b22) (neg2 b23) (neg2 b50)
  have b78 : v 78 := u7x6 (d2089 v h) b52 b63 (neg2 b49) (neg2 b46) (neg2 b91) (neg2 b89)
  exact u2x2 (d1884 v h) (neg2 b78) b51

theorem d4019 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 50 ∨ v 61 ∨ v 62 ∨ ¬ v 89 ∨ ¬ v 46 ∨ ¬ v 31 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b23 : v 23 := u4x0 h.g4.c877 b26 b59 b61
  have b22 : v 22 := u4x0 h.g4.c853 b26 (neg2 b67) b62
  have b52 : ¬ v 52 := u4x3 h.g2.c443 (neg2 b22) (neg2 b24) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g2.c442 (neg2 b22) (neg2 b23) (neg2 b50)
  have b78 : v 78 := u7x6 (d2089 v h) b52 b63 (neg2 b49) (neg2 b46) (neg2 b91) (neg2 b89)
  exact u2x2 (d1884 v h) (neg2 b78) b51

theorem d4020 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 12 ∨ v 62 ∨ ¬ v 89 ∨ ¬ v 34 ∨ ¬ v 46 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b31 : v 31 := u6x0 (d4014 v h) (neg2 b49) (neg2 b33) b66 b8 b63
  have b6 : ¬ v 6 := u4x0 h.g0.c203 (neg2 b12) (neg2 b31) (neg2 b34)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b29 : ¬ v 29 := u5x0 (d3988 v h) (neg2 b33) b66 b8 b63
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b50 : v 50 := u8x0 (d4017 v h) (neg2 b47) b62 (neg2 b89) (neg2 b49) b69 (neg2 b33) b63
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b24 : ¬ v 24 := u11x0 (d4019 v h) (neg2 b50) b61 b62 (neg2 b89) (neg2 b46) (neg2 b31) (neg2 b49) (neg2 b33) b8 b63
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b39 : v 39 := u8x1 (d3008 v h) b68 b66 (neg2 b34) (neg2 b31) (neg2 b91) (neg2 b89) b8
  have b53 : v 53 := u4x0 h.g7.c1324 b66 b55 b68
  have b40 : ¬ v 40 := u4x1 h.g3.c541 (neg2 b39) (neg2 b46) (neg2 b47)
  have b36 : ¬ v 36 := u4x0 h.g3.c549 (neg2 b39) (neg2 b50) (neg2 b53)
  exact u4x4 h.g5.c1039 b36 b40 b60 b62

theorem d4021 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 34 ∨ v 48 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b31 : v 31 := u6x0 (d4014 v h) (neg2 b49) (neg2 b33) b66 b8 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b46 : v 46 := u7x0 (d2884 v h) b66 (neg2 b33) (neg2 b91) (neg2 b31) b63 b48
  have b29 : ¬ v 29 := u5x0 (d3988 v h) (neg2 b33) b66 b8 b63
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b5 : ¬ v 5 := u9x0 (d4016 v h) (neg2 b89) (neg2 b34) (neg2 b46) b48 (neg2 b31) (neg2 b33) b8 b63
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b12 : v 12 := u11x0 (d4018 v h) b62 (neg2 b89) (neg2 b46) b48 (neg2 b31) (neg2 b49) b69 (neg2 b33) b8 b63
  have b6 : ¬ v 6 := u4x0 h.g0.c203 (neg2 b12) (neg2 b31) (neg2 b34)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b47 : ¬ v 47 := u11x0 (d4020 v h) (neg2 b12) b62 (neg2 b89) (neg2 b34) (neg2 b46) (neg2 b49) (neg2 b33) b66 b8 b63
  have b43 : v 43 := u4x0 h.g6.c1147 b47 b60 b62
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b72 : ¬ v 72 := u3x0 (d3032 v h) (neg2 b44) (neg2 b43)
  have b40 : v 40 := u6x0 (d3813 v h) b59 (neg2 b43) b62 (neg2 b44) b61
  have b64 : v 64 := u3x1 (d1857 v h) b14 b6
  have b38 : ¬ v 38 := u4x2 h.g2.c475 (neg2 b31) (neg2 b33) (neg2 b40)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b19 : v 19 := u6x0 (d3730 v h) b61 b48 b62 (neg2 b64) b47
  have b74 : ¬ v 74 := u3x1 h.g7.c1417 (neg2 b89) b38
  have b39 : ¬ v 39 := u4x2 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b40)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  exact u3x3 h.g8.c1434 (neg2 b91) (neg2 b73) b39

theorem d4022 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 34 ∨ v 48 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b31 : v 31 := u6x0 (d4014 v h) (neg2 b49) (neg2 b33) b66 b8 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u8x0 (d4021 v h) (neg2 b34) b48 (neg2 b49) (neg2 b33) b66 b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b46 : v 46 := u7x0 (d2884 v h) b66 (neg2 b33) (neg2 b91) (neg2 b31) b63 b48
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b11 : ¬ v 11 := u4x1 h.g0.c77 (neg2 b5) (neg2 b31) (neg2 b34)
  have b12 : v 12 := u5x0 (d4015 v h) (neg2 b5) (neg2 b31) b8 b63
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b75 : v 75 := u11x0 (d3996 v h) b23 (neg2 b88) (neg2 b12) (neg2 b34) b48 (neg2 b49) (neg2 b33) b66 b8 b63
  have b68 : ¬ v 68 := u4x3 h.g4.c878 b23 b26 b59
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b7 : v 7 := u3x2 (d1852 v h) b68 b11
  exact u3x3 (d1791 v h) (neg2 b44) (neg2 b7) (neg2 b46)

theorem d4023 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 48 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b31 : v 31 := u6x0 (d4014 v h) (neg2 b49) (neg2 b33) b66 b8 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b46 : v 46 := u7x0 (d2884 v h) b66 (neg2 b33) (neg2 b91) (neg2 b31) b63 b48
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u8x0 (d4021 v h) (neg2 b34) b48 (neg2 b49) (neg2 b33) b66 b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b5 : ¬ v 5 := u8x0 (d4022 v h) (neg2 b34) b48 (neg2 b49) (neg2 b33) b66 b8 b63
  have b75 : v 75 := u10x0 (d4008 v h) (neg2 b88) (neg2 b34) b5 b48 (neg2 b49) (neg2 b33) b66 b8 b63
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b45 : ¬ v 45 := u2x0 (d2531 v h) (neg2 b75)
  have b65 : v 65 := u4x3 h.g6.c1198 b45 (neg2 b75) b48
  have b50 : v 50 := u11x0 (d4001 v h) (neg2 b65) (neg2 b75) (neg2 b88) (neg2 b64) (neg2 b34) (neg2 b49) (neg2 b33) b66 b8 b63
  have b68 : ¬ v 68 := u4x2 (d2567 v h) (neg2 b67) b26 (neg2 b75)
  have b56 : ¬ v 56 := u4x3 h.g3.c573 (neg2 b43) (neg2 b49) (neg2 b50)
  have b53 : ¬ v 53 := u4x3 h.g3.c570 (neg2 b43) (neg2 b46) (neg2 b50)
  have b12 : v 12 := u3x1 (d1870 v h) b68 b8
  have b55 : v 55 := u4x2 h.g7.c1326 b53 b66 b56
  exact u3x3 (d1835 v h) (neg2 b55) (neg2 b12) (neg2 b50)

theorem d4024 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 89 ∨ ¬ v 46 ∨ ¬ v 31 ∨ ¬ v 49 ∨ ¬ v 33 ∨ ¬ v 91 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b52 : v 52 := u7x0 (d2089 v h) b63 (neg2 b49) (neg2 b46) (neg2 b91) (neg2 b89) b78
  have b54 : ¬ v 54 := u4x3 h.g2.c517 (neg2 b31) (neg2 b33) (neg2 b52)
  have b79 : v 79 := u4x2 (d1672 v h) b50 b54 b60
  have b56 : v 56 := u4x3 h.g6.c1257 b50 b54 b60
  have b53 : v 53 := u3x2 h.g8.c1436 (neg2 b91) (neg2 b79)
  exact u4x4 h.g3.c585 (neg2 b46) (neg2 b49) (neg2 b53) (neg2 b56)

theorem d4025 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 5 ∨ ¬ v 89 ∨ v 34 ∨ ¬ v 31 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b12 : v 12 := u5x0 (d4015 v h) (neg2 b5) (neg2 b31) b8 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b61 : v 61 := u6x4 (d3210 v h) (neg2 b24) (neg2 b31) (neg2 b33) (neg2 b67) (neg2 b5)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b6 : v 6 := u3x2 h.g7.c1414 (neg2 b89) (neg2 b61)
  have b28 : v 28 := u4x3 h.g4.c882 b23 b26 (neg2 b67)
  have b68 : ¬ v 68 := u4x3 h.g4.c878 b23 b26 b59
  have b11 : ¬ v 11 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b12)
  have b35 : ¬ v 35 := u4x3 h.g1.c393 (neg2 b24) (neg2 b28) (neg2 b31)
  have b7 : v 7 := u3x2 (d1852 v h) b68 b11
  exact u6x6 (d3243 v h) b35 b34 b66 (neg2 b5) b63 (neg2 b7)

theorem d4026 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 89 ∨ v 48 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b31 : v 31 := u6x0 (d4014 v h) (neg2 b49) (neg2 b33) b66 b8 b63
  have b46 : v 46 := u7x0 (d2884 v h) b66 (neg2 b33) (neg2 b91) (neg2 b31) b63 b48
  have b50 : v 50 := u8x0 (d4024 v h) (neg2 b89) (neg2 b46) (neg2 b31) (neg2 b49) (neg2 b33) (neg2 b91) b63
  have b34 : ¬ v 34 := u7x0 (d4023 v h) b48 (neg2 b49) (neg2 b33) b66 b8 b63
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b74 : ¬ v 74 := u6x0 (d2887 v h) (neg2 b89) (neg2 b33) b59 (neg2 b31) (neg2 b5)
  have b12 : v 12 := u5x0 (d4015 v h) (neg2 b5) (neg2 b31) b8 b63
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b24 : ¬ v 24 := u9x0 (d4025 v h) (neg2 b5) (neg2 b89) b34 (neg2 b31) (neg2 b33) b66 b8 b63
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b32 : v 32 := u4x0 h.g5.c1000 b66 b34 b68
  have b39 : v 39 := u5x0 (d2888 v h) b74 (neg2 b12) b68 (neg2 b91)
  have b53 : v 53 := u4x0 h.g7.c1324 b66 b55 b68
  have b42 : ¬ v 42 := u4x1 h.g3.c543 (neg2 b39) (neg2 b46) (neg2 b49)
  have b40 : ¬ v 40 := u4x3 h.g2.c478 (neg2 b32) (neg2 b33) (neg2 b39)
  have b36 : ¬ v 36 := u4x0 h.g3.c549 (neg2 b39) (neg2 b50) (neg2 b53)
  exact u4x4 h.g5.c1041 b36 b40 b60 b42

theorem d4027 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ v 34 ∨ ¬ v 46 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b32 : ¬ v 32 := u4x0 h.g2.c499 (neg2 b33) (neg2 b46) (neg2 b47)
  exact u4x4 h.g5.c1002 b32 b66 b34 b35

theorem d4028 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 48 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b31 : v 31 := u6x0 (d4014 v h) (neg2 b49) (neg2 b33) b66 b8 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b46 : v 46 := u7x0 (d2884 v h) b66 (neg2 b33) (neg2 b91) (neg2 b31) b63 b48
  have b34 : ¬ v 34 := u7x0 (d4023 v h) b48 (neg2 b49) (neg2 b33) b66 b8 b63
  have b47 : ¬ v 47 := u6x0 (d4027 v h) b34 (neg2 b46) (neg2 b49) (neg2 b33) b66
  have b29 : ¬ v 29 := u5x0 (d3988 v h) (neg2 b33) b66 b8 b63
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b50 : v 50 := u8x0 (d4024 v h) (neg2 b89) (neg2 b46) (neg2 b31) (neg2 b49) (neg2 b33) (neg2 b91) b63
  have b5 : ¬ v 5 := u8x0 (d4026 v h) (neg2 b89) b48 (neg2 b49) (neg2 b33) b66 b8 b63
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b12 : v 12 := u11x0 (d4018 v h) b62 (neg2 b89) (neg2 b46) b48 (neg2 b31) (neg2 b49) b69 (neg2 b33) b8 b63
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b43 : v 43 := u4x0 h.g6.c1147 b47 b60 b62
  have b56 : ¬ v 56 := u4x3 h.g3.c573 (neg2 b43) (neg2 b49) (neg2 b50)
  have b53 : ¬ v 53 := u4x3 h.g3.c570 (neg2 b43) (neg2 b46) (neg2 b50)
  exact u4x4 h.g7.c1326 b53 b66 b55 b56

theorem d4029 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 48 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b31 : v 31 := u6x0 (d4014 v h) (neg2 b49) (neg2 b33) b66 b8 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u7x0 (d4028 v h) b48 (neg2 b49) (neg2 b33) b66 b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b34 : ¬ v 34 := u7x0 (d4023 v h) b48 (neg2 b49) (neg2 b33) b66 b8 b63
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b28 : v 28 := u4x3 h.g4.c882 b23 b26 (neg2 b67)
  have b68 : ¬ v 68 := u4x3 h.g4.c878 b23 b26 b59
  have b45 : ¬ v 45 := u4x2 h.g2.c435 (neg2 b24) (neg2 b28) (neg2 b49)
  have b35 : ¬ v 35 := u4x3 h.g1.c393 (neg2 b24) (neg2 b28) (neg2 b31)
  have b32 : v 32 := u4x0 h.g5.c1000 b66 b34 b68
  have b65 : v 65 := u4x3 h.g6.c1189 b45 b63 b48
  have b75 : v 75 := u5x1 (d2903 v h) b45 (neg2 b88) b63 b48
  have b19 : ¬ v 19 := u4x1 h.g1.c310 (neg2 b18) (neg2 b32) (neg2 b33)
  have b16 : ¬ v 16 := u6x1 (d2351 v h) (neg2 b75) b35 b19 (neg2 b49) (neg2 b32)
  exact u4x4 h.g4.c800 b16 b19 (neg2 b64) (neg2 b65)

theorem d4030 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 88 ∨ v 48 ∨ ¬ v 31 ∨ ¬ v 33 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b68 : v 68 := u3x0 (d1870 v h) b12 b8
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  have b75 : ¬ v 75 := u4x3 (d2567 v h) (neg2 b67) b26 (neg2 b68)
  have b45 : ¬ v 45 := u6x3 (d2123 v h) (neg2 b33) (neg2 b24) b59 b61 (neg2 b31)
  exact u5x5 (d2903 v h) b45 b75 (neg2 b88) b63 b48

theorem d4031 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ v 34 ∨ ¬ v 46 ∨ ¬ v 31 ∨ ¬ v 49 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b35 : ¬ v 35 := u4x1 h.g2.c498 (neg2 b31) (neg2 b45) (neg2 b49)
  have b32 : ¬ v 32 := u4x1 h.g2.c495 (neg2 b31) (neg2 b45) (neg2 b46)
  exact u4x4 h.g5.c1002 b32 b66 b34 b35

theorem d4032 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b31 : v 31 := u6x0 (d4014 v h) (neg2 b49) (neg2 b33) b66 b8 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b46 : v 46 := u7x0 (d2884 v h) b66 (neg2 b33) (neg2 b91) (neg2 b31) b63 b48
  have b34 : ¬ v 34 := u7x0 (d4023 v h) b48 (neg2 b49) (neg2 b33) b66 b8 b63
  have b89 : ¬ v 89 := u7x0 (d4028 v h) b48 (neg2 b49) (neg2 b33) b66 b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b23 : v 23 := u7x0 (d4029 v h) b48 (neg2 b49) (neg2 b33) b66 b8 b63
  have b45 : ¬ v 45 := u6x0 (d4031 v h) b34 (neg2 b46) (neg2 b31) (neg2 b49) b66
  have b75 : v 75 := u5x1 (d2903 v h) b45 (neg2 b88) b63 b48
  have b28 : v 28 := u4x0 (d2547 v h) b26 (neg2 b67) (neg2 b75)
  exact u4x4 (d2548 v h) (neg2 b23) (neg2 b28) (neg2 b24) (neg2 b75)

theorem d4033 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 89 ∨ ¬ v 48 ∨ ¬ v 31 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b61 : v 61 := u7x3 (d3980 v h) (neg2 b48) (neg2 b34) b43 (neg2 b49) (neg2 b33) b8
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b6 : v 6 := u3x2 h.g7.c1414 (neg2 b89) (neg2 b61)
  exact u4x4 h.g0.c203 (neg2 b6) (neg2 b12) (neg2 b31) (neg2 b34)

theorem d4034 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 89 ∨ v 43 ∨ ¬ v 31 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b47 : v 47 := u4x3 (d2033 v h) b43 b60 b76
  have b45 : v 45 := u3x2 h.g7.c1418 (neg2 b89) (neg2 b77)
  exact u4x4 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b45) (neg2 b47)

theorem d4035 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b48 : v 48 := u6x0 (d4032 v h) (neg2 b49) (neg2 b33) b66 b8 b63
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b31 : v 31 := u6x0 (d4014 v h) (neg2 b49) (neg2 b33) b66 b8 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b34 : ¬ v 34 := u7x0 (d4033 v h) (neg2 b89) (neg2 b48) (neg2 b31) (neg2 b49) (neg2 b33) b8
  have b76 : v 76 := u5x0 (d4034 v h) (neg2 b89) b43 (neg2 b31) (neg2 b33)
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b47 : ¬ v 47 := u6x0 (d4027 v h) b34 (neg2 b46) (neg2 b49) (neg2 b33) b66
  have b61 : v 61 := u6x3 (d3976 v h) b47 b43 (neg2 b48) (neg2 b49) b8
  have b62 : v 62 := u4x3 h.g6.c1147 b43 b47 b60
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b6 : v 6 := u3x2 h.g7.c1414 (neg2 b89) (neg2 b61)
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  have b7 : ¬ v 7 := u9x7 (d3365 v h) (neg2 b33) b59 (neg2 b49) b66 (neg2 b6) (neg2 b5) b63 (neg2 b48)
  have b11 : ¬ v 11 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b12)
  exact u3x3 (d1853 v h) (neg2 b62) b7 b11

theorem d4036 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 88 ∨ v 43 ∨ ¬ v 48 ∨ ¬ v 31 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b45 : ¬ v 45 := u4x2 h.g2.c497 (neg2 b31) (neg2 b34) (neg2 b48)
  have b47 : ¬ v 47 := u4x2 h.g2.c502 (neg2 b33) (neg2 b34) (neg2 b48)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  exact u4x4 (d2033 v h) b43 b60 b76 b47

theorem d4037 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 79 ∨ ¬ v 47 ∨ ¬ v 88 ∨ ¬ v 48 ∨ ¬ v 31 ∨ ¬ v 33 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b54 : v 54 := u4x1 (d1672 v h) b50 b79 b60
  exact u8x8 (d3351 v h) (neg2 b54) (neg2 b31) (neg2 b47) (neg2 b88) (neg2 b33) b78 b63 (neg2 b48)

theorem d4039 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 50 ∨ v 19 ∨ v 26 ∨ ¬ v 24 ∨ ¬ v 64 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b68 : v 68 := u3x0 (d1870 v h) b12 b8
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  have b22 : v 22 := u4x0 h.g4.c851 b26 b60 (neg2 b68)
  have b16 : v 16 := u4x0 h.g4.c799 b19 (neg2 b64) b61
  have b6 : ¬ v 6 := u3x2 (d1808 v h) (neg2 b22) (neg2 b24)
  have b52 : ¬ v 52 := u4x3 h.g2.c443 (neg2 b22) (neg2 b24) (neg2 b50)
  have b28 : ¬ v 28 := u3x0 (d1812 v h) (neg2 b14) (neg2 b22)
  have b15 : ¬ v 15 := u5x3 (d2360 v h) (neg2 b67) b26 b28 (neg2 b16)
  exact u6x6 (d1899 v h) b12 b19 b15 b6 b52 (neg2 b50)

theorem d4041 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 51 ∨ ¬ v 50 ∨ v 26 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b23 : v 23 := u4x0 h.g4.c878 b26 b59 (neg2 b68)
  have b22 : v 22 := u4x0 h.g4.c851 b26 b60 (neg2 b68)
  exact u4x4 h.g2.c442 (neg2 b22) (neg2 b23) (neg2 b50) (neg2 b51)

theorem d4042 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b31 : v 31 := u6x0 (d4014 v h) (neg2 b49) (neg2 b33) b66 b8 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u6x0 (d4035 v h) (neg2 b49) (neg2 b33) b66 b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b48 : v 48 := u6x0 (d4032 v h) (neg2 b49) (neg2 b33) b66 b8 b63
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b32 : v 32 := u6x2 (d3424 v h) (neg2 b47) (neg2 b49) (neg2 b33) b66 (neg2 b48)
  have b79 : ¬ v 79 := u5x0 (d2046 v h) (neg2 b91) (neg2 b32) (neg2 b88) (neg2 b31)
  have b40 : ¬ v 40 := u7x0 (d3805 v h) (neg2 b48) (neg2 b49) (neg2 b32) b66 (neg2 b47) (neg2 b33)
  have b19 : ¬ v 19 := u4x1 h.g1.c310 (neg2 b18) (neg2 b32) (neg2 b33)
  have b50 : v 50 := u8x0 (d4037 v h) b79 (neg2 b47) (neg2 b88) (neg2 b48) (neg2 b31) (neg2 b33) b63
  have b12 : v 12 := u7x0 (d4039 v h) (neg2 b50) b19 b26 (neg2 b24) (neg2 b64) b8
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b78 : v 78 := u8x0 (d2244 v h) b55 b63 b66 b79 (neg2 b32) (neg2 b31) (neg2 b88)
  have b51 : v 51 := u2x1 (d1884 v h) (neg2 b78)
  have b42 : v 42 := u5x1 (d3994 v h) b40 (neg2 b51) (neg2 b50) b59
  have b41 : ¬ v 41 := u4x0 h.g3.c546 (neg2 b42) (neg2 b48) (neg2 b49)
  have b68 : ¬ v 68 := u5x0 (d4041 v h) (neg2 b51) (neg2 b50) b26 b59
  have b53 : v 53 := u4x0 h.g7.c1324 b66 b55 b68
  have b39 : v 39 := u4x0 h.g6.c1126 b40 b41 b68
  have b52 : ¬ v 52 := u4x2 h.g2.c516 (neg2 b31) (neg2 b32) (neg2 b53)
  have b56 : ¬ v 56 := u4x3 h.g3.c564 (neg2 b39) (neg2 b42) (neg2 b53)
  exact u4x4 h.g7.c1299 b52 b63 b55 b56

theorem d4043 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b31 : v 31 := u6x0 (d4014 v h) (neg2 b49) (neg2 b33) b66 b8 b63
  have b48 : v 48 := u6x0 (d4032 v h) (neg2 b49) (neg2 b33) b66 b8 b63
  have b43 : ¬ v 43 := u4x0 (d3247 v h) (neg2 b49) b8 (neg2 b48)
  have b89 : ¬ v 89 := u6x0 (d4035 v h) (neg2 b49) (neg2 b33) b66 b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b34 : ¬ v 34 := u6x0 (d4036 v h) (neg2 b88) b43 (neg2 b48) (neg2 b31) (neg2 b33)
  have b47 : ¬ v 47 := u6x0 (d4042 v h) (neg2 b49) (neg2 b33) b66 b8 b63
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b45 : v 45 := u3x2 h.g7.c1410 (neg2 b88) (neg2 b76)
  exact u6x6 (d4031 v h) (neg2 b45) b34 (neg2 b46) (neg2 b31) (neg2 b49) b66

theorem d4044 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 38 ∨ ¬ v 40 ∨ v 62 ∨ ¬ v 43 ∨ ¬ v 45 ∨ ¬ v 67 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b22 : ¬ v 22 := u4x0 h.g2.c422 (neg2 b24) (neg2 b43) (neg2 b45)
  have b26 : ¬ v 26 := u4x1 h.g2.c412 (neg2 b24) (neg2 b38) (neg2 b40)
  exact u4x4 h.g4.c853 b22 b26 (neg2 b67) b62

theorem d4045 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 31 ∨ ¬ v 45 ∨ ¬ v 46 ∨ v 49 ∨ v 69 ∨ ¬ v 33 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b47 : ¬ v 47 := u4x3 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b46)
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b72 : ¬ v 72 := u3x0 (d3032 v h) (neg2 b44) (neg2 b43)
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b40 : v 40 := u6x0 (d3813 v h) b59 (neg2 b43) b62 (neg2 b44) b61
  have b39 : ¬ v 39 := u4x2 h.g2.c478 (neg2 b32) (neg2 b33) (neg2 b40)
  have b73 : ¬ v 73 := u3x1 h.g8.c1434 (neg2 b91) b39
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b38 : v 38 := u3x2 h.g7.c1417 (neg2 b89) (neg2 b74)
  have b24 : ¬ v 24 := u7x0 (d4044 v h) (neg2 b38) (neg2 b40) b62 (neg2 b43) (neg2 b45) (neg2 b67)
  have b28 : v 28 := u4x3 h.g4.c891 b24 b63 (neg2 b67)
  have b26 : ¬ v 26 := u4x0 h.g2.c398 (neg2 b28) (neg2 b33) (neg2 b35)
  have b23 : v 23 := u4x0 h.g4.c877 b26 b59 b61
  have b22 : v 22 := u4x0 h.g4.c853 b26 (neg2 b67) b62
  exact u4x4 h.g2.c421 (neg2 b22) (neg2 b23) (neg2 b43) (neg2 b44)

theorem d4047 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 55 ∨ v 26 ∨ ¬ v 50 ∨ ¬ v 24 ∨ ¬ v 88 ∨ v 59 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b22 : v 22 := u4x0 h.g4.c851 b26 b60 (neg2 b68)
  have b51 : ¬ v 51 := u5x1 (d4041 v h) (neg2 b68) (neg2 b50) b26 b59
  have b52 : ¬ v 52 := u4x3 h.g2.c443 (neg2 b22) (neg2 b24) (neg2 b50)
  have b78 : ¬ v 78 := u2x0 (d1884 v h) b51
  exact u5x5 (d1990 v h) b52 (neg2 b88) b55 b63 b78

theorem d4048 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 50 ∨ ¬ v 88 ∨ ¬ v 45 ∨ ¬ v 46 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b19 : ¬ v 19 := u4x1 h.g1.c352 (neg2 b18) (neg2 b46) (neg2 b47)
  have b26 : ¬ v 26 := u4x1 h.g2.c433 (neg2 b24) (neg2 b45) (neg2 b47)
  have b12 : v 12 := u7x0 (d4039 v h) (neg2 b50) b19 b26 (neg2 b24) (neg2 b64) b8
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b68 : ¬ v 68 := u8x0 (d4047 v h) b55 b26 (neg2 b50) (neg2 b24) (neg2 b88) b59 b63
  have b53 : v 53 := u4x0 h.g7.c1324 b66 b55 b68
  have b52 : ¬ v 52 := u4x2 h.g3.c579 (neg2 b45) (neg2 b46) (neg2 b53)
  have b15 : ¬ v 15 := u4x0 h.g1.c360 (neg2 b18) (neg2 b50) (neg2 b53)
  have b65 : v 65 := u4x3 h.g7.c1297 b52 b63 b55
  exact u6x6 (d2106 v h) b19 b15 b59 (neg2 b91) (neg2 b18) (neg2 b65)

theorem d4049 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 48 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b49 : ¬ v 49 := u5x0 (d4043 v h) (neg2 b33) b66 b8 b63
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b29 : ¬ v 29 := u5x0 (d3988 v h) (neg2 b33) b66 b8 b63
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u9x0 (d4045 v h) b31 (neg2 b45) (neg2 b46) b49 b69 (neg2 b33) b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b34 : v 34 := u5x1 (d3350 v h) b31 (neg2 b88) b69 b63
  have b79 : ¬ v 79 := u5x0 (d2182 v h) (neg2 b45) (neg2 b88) (neg2 b91) (neg2 b46)
  have b50 : v 50 := u9x4 (d3979 v h) b48 (neg2 b88) (neg2 b34) b75 (neg2 b33) b66 (neg2 b91) b63
  have b47 : ¬ v 47 := u8x0 (d4048 v h) (neg2 b50) (neg2 b88) (neg2 b45) (neg2 b46) b66 b8 b63
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b52 : ¬ v 52 := u4x3 h.g3.c569 (neg2 b43) (neg2 b45) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g3.c568 (neg2 b43) (neg2 b44) (neg2 b50)
  have b78 : ¬ v 78 := u2x0 (d1884 v h) b51
  have b55 : v 55 := u5x2 (d1990 v h) b52 (neg2 b88) b63 b78
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b54 : ¬ v 54 := u4x2 h.g3.c523 (neg2 b33) (neg2 b34) (neg2 b55)
  exact u4x4 h.g6.c1283 b51 b54 b59 (neg2 b80)

theorem d4050 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 34 ∨ ¬ v 44 ∨ ¬ v 43 ∨ ¬ v 31 ∨ ¬ v 45 ∨ ¬ v 33 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b24 : ¬ v 24 := u6x1 (d2123 v h) (neg2 b33) b59 (neg2 b45) b61 (neg2 b31)
  have b40 : v 40 := u6x0 (d3813 v h) b59 (neg2 b43) b62 (neg2 b44) b61
  have b28 : v 28 := u4x3 h.g4.c891 b24 b63 (neg2 b67)
  have b38 : ¬ v 38 := u4x2 h.g2.c475 (neg2 b31) (neg2 b33) (neg2 b40)
  have b41 : ¬ v 41 := u4x3 h.g2.c481 (neg2 b33) (neg2 b34) (neg2 b40)
  have b42 : v 42 := u4x3 h.g5.c1083 b38 b63 b41
  have b26 : ¬ v 26 := u4x0 h.g2.c419 (neg2 b28) (neg2 b40) (neg2 b42)
  have b22 : v 22 := u4x0 h.g4.c853 b26 (neg2 b67) b62
  have b23 : v 23 := u4x0 h.g4.c880 b26 (neg2 b67) b61
  exact u4x4 h.g2.c421 (neg2 b22) (neg2 b23) (neg2 b43) (neg2 b44)

theorem d4051 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b49 : ¬ v 49 := u5x0 (d4043 v h) (neg2 b33) b66 b8 b63
  have b29 : ¬ v 29 := u5x0 (d3988 v h) (neg2 b33) b66 b8 b63
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b31 : v 31 := u6x0 (d4049 v h) b48 (neg2 b33) b66 b8 b63
  have b32 : ¬ v 32 := u4x1 h.g2.c495 (neg2 b31) (neg2 b45) (neg2 b46)
  have b47 : ¬ v 47 := u4x3 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b45)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b34 : v 34 := u4x2 h.g5.c1001 b32 b66 (neg2 b71)
  have b89 : ¬ v 89 := u9x0 (d4050 v h) (neg2 b34) (neg2 b44) (neg2 b43) (neg2 b31) (neg2 b45) (neg2 b33) b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b12 : v 12 := u7x0 (d4030 v h) (neg2 b88) b48 (neg2 b31) (neg2 b33) b8 b63
  have b50 : v 50 := u9x4 (d3979 v h) b48 (neg2 b88) (neg2 b34) b75 (neg2 b33) b66 (neg2 b91) b63
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b22 : ¬ v 22 := u4x0 h.g2.c422 (neg2 b24) (neg2 b43) (neg2 b45)
  have b53 : ¬ v 53 := u4x3 h.g3.c570 (neg2 b43) (neg2 b46) (neg2 b50)
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b68 : ¬ v 68 := u4x3 h.g4.c851 b22 b26 b60
  exact u4x4 h.g7.c1324 b53 b66 b55 b68

theorem d4052 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 89 ∨ ¬ v 33 ∨ ¬ v 91 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b54 : ¬ v 54 := u8x0 (d2008 v h) (neg2 b45) (neg2 b47) (neg2 b33) (neg2 b89) (neg2 b35) b63 b78
  have b79 : v 79 := u4x2 (d1672 v h) b50 b54 b60
  have b56 : v 56 := u4x3 h.g6.c1257 b50 b54 b60
  have b53 : v 53 := u3x2 h.g8.c1436 (neg2 b91) (neg2 b79)
  exact u4x4 h.g3.c522 (neg2 b32) (neg2 b35) (neg2 b53) (neg2 b56)

theorem d4053 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 26 ∨ ¬ v 24 ∨ ¬ v 50 ∨ ¬ v 89 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b68 : v 68 := u3x0 (d1870 v h) b12 b8
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b22 : v 22 := u4x0 h.g4.c851 b26 b60 (neg2 b68)
  have b51 : ¬ v 51 := u5x1 (d4041 v h) (neg2 b68) (neg2 b50) b26 b59
  have b56 : ¬ v 56 := u3x0 (d1836 v h) (neg2 b14) (neg2 b50)
  have b52 : ¬ v 52 := u4x3 h.g2.c443 (neg2 b22) (neg2 b24) (neg2 b50)
  have b78 : ¬ v 78 := u2x0 (d1884 v h) b51
  exact u5x5 (d2004 v h) b52 b56 (neg2 b89) b63 b78

theorem d4054 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 50 ∨ ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 89 ∨ ¬ v 48 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b27 : ¬ v 27 := u4x1 h.g2.c434 (neg2 b24) (neg2 b45) (neg2 b48)
  have b26 : ¬ v 26 := u4x1 h.g2.c433 (neg2 b24) (neg2 b45) (neg2 b47)
  have b12 : v 12 := u7x0 (d4053 v h) b26 (neg2 b24) (neg2 b50) (neg2 b89) b8 b63
  have b6 : ¬ v 6 := u4x0 h.g1.c245 (neg2 b12) (neg2 b45) (neg2 b48)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b23 : v 23 := u4x0 h.g4.c883 b26 b27 b61
  have b5 : ¬ v 5 := u3x1 (d1772 v h) (neg2 b23) (neg2 b24)
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b22 : v 22 := u4x0 h.g4.c853 b26 (neg2 b67) b62
  have b52 : ¬ v 52 := u4x3 h.g2.c443 (neg2 b22) (neg2 b24) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g2.c442 (neg2 b22) (neg2 b23) (neg2 b50)
  have b78 : v 78 := u7x1 (d2872 v h) b52 (neg2 b32) (neg2 b35) (neg2 b91) (neg2 b89) b63
  exact u2x2 (d1884 v h) (neg2 b78) b51

theorem d4055 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 31 ∨ ¬ v 89 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b29 : ¬ v 29 := u5x0 (d3988 v h) (neg2 b33) b66 b8 b63
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b48 : v 48 := u5x0 (d4051 v h) (neg2 b33) b66 b8 b63
  have b49 : ¬ v 49 := u5x0 (d4043 v h) (neg2 b33) b66 b8 b63
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b47 : v 47 := u4x1 h.g6.c1149 b43 b60 b49
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  have b50 : v 50 := u9x0 (d4052 v h) (neg2 b45) (neg2 b47) (neg2 b32) (neg2 b35) (neg2 b89) (neg2 b33) (neg2 b91) b63
  have b24 : ¬ v 24 := u10x0 (d4054 v h) (neg2 b50) (neg2 b45) (neg2 b47) (neg2 b32) (neg2 b35) (neg2 b89) (neg2 b48) b8 b63
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b28 : v 28 := u4x3 h.g4.c891 b24 b63 (neg2 b67)
  have b12 : v 12 := u3x1 (d1870 v h) b68 b8
  have b26 : ¬ v 26 := u4x0 h.g2.c398 (neg2 b28) (neg2 b33) (neg2 b35)
  have b6 : ¬ v 6 := u4x0 h.g1.c245 (neg2 b12) (neg2 b45) (neg2 b48)
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b53 : v 53 := u4x0 h.g7.c1324 b66 b55 b68
  have b23 : v 23 := u4x0 h.g4.c880 b26 (neg2 b67) b61
  have b56 : ¬ v 56 := u4x3 h.g3.c522 (neg2 b32) (neg2 b35) (neg2 b53)
  have b54 : ¬ v 54 := u4x3 h.g3.c520 (neg2 b32) (neg2 b33) (neg2 b53)
  have b52 : v 52 := u4x0 h.g7.c1299 b63 b55 b56
  have b51 : v 51 := u4x0 h.g7.c1284 b54 b59 b56
  have b5 : ¬ v 5 := u3x0 (d1796 v h) (neg2 b52) (neg2 b51)
  have b22 : ¬ v 22 := u4x0 h.g2.c442 (neg2 b23) (neg2 b50) (neg2 b51)
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  exact u4x4 h.g4.c853 b22 b26 (neg2 b67) b62

theorem d4056 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 44 ∨ ¬ v 43 ∨ ¬ v 32 ∨ ¬ v 65 ∨ ¬ v 33 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  exact u4x4 h.g1.c310 (neg2 b18) (neg2 b19) (neg2 b32) (neg2 b33)

theorem d4057 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 43 ∨ ¬ v 32 ∨ ¬ v 89 ∨ ¬ v 48 ∨ v 49 ∨ ¬ v 33 ∨ v 66 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b72 : ¬ v 72 := u3x0 (d3032 v h) (neg2 b44) (neg2 b43)
  have b64 : ¬ v 64 := u7x0 (d4056 v h) (neg2 b44) (neg2 b43) (neg2 b32) (neg2 b65) (neg2 b33) (neg2 b91)
  have b5 : ¬ v 5 := u5x3 (d3521 v h) b47 b49 b64 b59
  have b45 : v 45 := u4x0 h.g6.c1203 b47 b64 b49
  have b62 : ¬ v 62 := u3x1 (d1838 v h) b5 b64
  have b39 : v 39 := u7x0 (d2463 v h) (neg2 b45) (neg2 b48) b72 b66 (neg2 b89) (neg2 b91)
  have b40 : v 40 := u6x0 (d3813 v h) b59 (neg2 b43) b62 (neg2 b44) b61
  exact u4x4 h.g2.c478 (neg2 b32) (neg2 b33) (neg2 b39) (neg2 b40)

theorem d4058 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 43 ∨ ¬ v 32 ∨ ¬ v 89 ∨ v 49 ∨ ¬ v 33 ∨ ¬ v 91 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b64 : v 64 := u4x2 h.g6.c1185 b45 b63 b49
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b44 : ¬ v 44 := u7x1 (d4056 v h) (neg2 b64) (neg2 b43) (neg2 b32) (neg2 b65) (neg2 b33) (neg2 b91)
  exact u2x2 (d1883 v h) (neg2 b75) b44

theorem d4059 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 89 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b48 : v 48 := u5x0 (d4051 v h) (neg2 b33) b66 b8 b63
  have b49 : ¬ v 49 := u5x0 (d4043 v h) (neg2 b33) b66 b8 b63
  have b29 : ¬ v 29 := u5x0 (d3988 v h) (neg2 b33) b66 b8 b63
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b43 : v 43 := u7x0 (d4055 v h) b31 (neg2 b89) (neg2 b33) b66 b8 b63
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b68 : v 68 := u3x0 (d1870 v h) b12 b8
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b47 : v 47 := u9x0 (d4057 v h) (neg2 b43) (neg2 b32) (neg2 b89) (neg2 b48) b49 (neg2 b33) b66 b8
  have b45 : v 45 := u8x0 (d4058 v h) (neg2 b43) (neg2 b32) (neg2 b89) b49 (neg2 b33) (neg2 b91) b63
  have b50 : v 50 := u9x0 (d4052 v h) (neg2 b45) (neg2 b47) (neg2 b32) (neg2 b35) (neg2 b89) (neg2 b33) (neg2 b91) b63
  exact u10x10 (d4054 v h) (neg2 b24) (neg2 b50) (neg2 b45) (neg2 b47) (neg2 b32) (neg2 b35) (neg2 b89) (neg2 b48) b8 b63

theorem d4060 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 31 ∨ ¬ v 89 ∨ v 49 ∨ ¬ v 33 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b47 : v 47 := u4x1 h.g6.c1149 b43 b60 b49
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  exact u4x4 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b45) (neg2 b47)

theorem d4061 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b48 : v 48 := u5x0 (d4051 v h) (neg2 b33) b66 b8 b63
  have b49 : ¬ v 49 := u5x0 (d4043 v h) (neg2 b33) b66 b8 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b31 : v 31 := u6x0 (d4059 v h) (neg2 b89) (neg2 b33) b66 b8 b63
  have b43 : v 43 := u6x0 (d4060 v h) (neg2 b31) (neg2 b89) b49 (neg2 b33) b63
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b68 : v 68 := u3x0 (d1870 v h) b12 b8
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  have b5 : ¬ v 5 := u5x1 (d4015 v h) b12 (neg2 b31) b8 b63
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b45 : ¬ v 45 := u6x3 (d2123 v h) (neg2 b33) (neg2 b24) b59 b61 (neg2 b31)
  have b75 : ¬ v 75 := u5x4 (d2497 v h) b26 (neg2 b67) b61 b62
  exact u5x5 (d2007 v h) b45 b75 b49 (neg2 b89) b63

theorem d4062 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 68 ∨ ¬ v 44 ∨ ¬ v 43 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b23 : v 23 := u4x0 h.g4.c878 b26 b59 (neg2 b68)
  have b22 : v 22 := u4x0 h.g4.c851 b26 b60 (neg2 b68)
  exact u4x4 h.g2.c421 (neg2 b22) (neg2 b23) (neg2 b43) (neg2 b44)

theorem d4063 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 26 ∨ ¬ v 44 ∨ ¬ v 43 ∨ ¬ v 34 ∨ ¬ v 24 ∨ ¬ v 88 ∨ ¬ v 48 ∨ ¬ v 33 ∨ v 59 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b52 : v 52 := u6x1 (d4012 v h) b50 (neg2 b88) (neg2 b34) (neg2 b33) b63
  have b54 : v 54 := u8x4 (d2234 v h) (neg2 b43) b60 b78 (neg2 b52) (neg2 b48) (neg2 b44) b59
  exact u4x4 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b52) (neg2 b54)

theorem d4064 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 88 ∨ ¬ v 48 ∨ v 49 ∨ ¬ v 33 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b47 : ¬ v 47 := u4x2 h.g2.c502 (neg2 b33) (neg2 b34) (neg2 b48)
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b68 : v 68 := u3x0 (d1870 v h) b12 b8
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  have b26 : v 26 := u5x0 (d4062 v h) (neg2 b68) (neg2 b44) (neg2 b43) b59
  have b50 : v 50 := u11x0 (d4063 v h) (neg2 b26) (neg2 b44) (neg2 b43) (neg2 b34) (neg2 b24) (neg2 b88) (neg2 b48) (neg2 b33) b59 b63
  have b55 : ¬ v 55 := u4x3 h.g3.c572 (neg2 b43) (neg2 b48) (neg2 b50)
  have b56 : ¬ v 56 := u3x0 (d1836 v h) (neg2 b14) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g3.c568 (neg2 b43) (neg2 b44) (neg2 b50)
  have b52 : v 52 := u4x0 h.g7.c1299 b63 b55 b56
  have b54 : v 54 := u4x1 h.g6.c1282 b51 b59 b61
  exact u4x4 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b52) (neg2 b54)

theorem d4065 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 23 ∨ v 61 ∨ ¬ v 77 ∨ ¬ v 47 ∨ ¬ v 31 ∨ ¬ v 24 ∨ ¬ v 88 ∨ ¬ v 48 ∨ ¬ v 33 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b45 : ¬ v 45 := u4x2 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b47)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b52 : v 52 := u8x0 (d2062 v h) b63 b60 (neg2 b77) b45 (neg2 b47) (neg2 b88) b50
  have b79 : v 79 := u8x1 (d4037 v h) b50 (neg2 b47) (neg2 b88) (neg2 b48) (neg2 b31) (neg2 b33) b63
  have b54 : ¬ v 54 := u8x0 (d3351 v h) (neg2 b31) (neg2 b47) (neg2 b88) (neg2 b33) b78 b63 (neg2 b48)
  have b51 : ¬ v 51 := u4x2 h.g2.c448 (neg2 b23) (neg2 b24) (neg2 b52)
  exact u4x4 h.g7.c1285 b51 b54 (neg2 b79) b61

theorem d4066 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 43 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b49 : ¬ v 49 := u5x0 (d4043 v h) (neg2 b33) b66 b8 b63
  have b29 : ¬ v 29 := u5x0 (d3988 v h) (neg2 b33) b66 b8 b63
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u5x0 (d4061 v h) (neg2 b33) b66 b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b48 : v 48 := u5x0 (d4051 v h) (neg2 b33) b66 b8 b63
  have b34 : ¬ v 34 := u7x0 (d4064 v h) (neg2 b88) (neg2 b48) b49 (neg2 b33) b8 b63
  have b31 : v 31 := u5x0 (d3350 v h) b34 (neg2 b88) b69 b63
  have b47 : v 47 := u4x1 h.g6.c1149 b43 b60 b49
  have b45 : ¬ v 45 := u4x2 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b47)
  have b76 : ¬ v 76 := u4x2 h.g6.c1188 b45 b63 b49
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b68 : v 68 := u3x0 (d1870 v h) b12 b8
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  have b23 : v 23 := u4x0 h.g4.c878 b26 b59 (neg2 b68)
  have b50 : v 50 := u11x0 (d4065 v h) (neg2 b23) b61 (neg2 b77) (neg2 b47) (neg2 b31) (neg2 b24) (neg2 b88) (neg2 b48) (neg2 b33) b63
  have b51 : ¬ v 51 := u5x1 (d4041 v h) (neg2 b68) (neg2 b50) b26 b59
  have b19 : v 19 := u7x2 (d4039 v h) b12 (neg2 b50) b26 (neg2 b24) (neg2 b64) b8
  have b55 : v 55 := u8x1 (d4047 v h) (neg2 b68) b26 (neg2 b50) (neg2 b24) (neg2 b88) b59 b63
  have b54 : v 54 := u4x1 h.g6.c1282 b51 b59 b61
  exact u8x8 (d2220 v h) (neg2 b47) (neg2 b54) (neg2 b55) (neg2 b18) (neg2 b91) (neg2 b19) b75 b66

theorem d4067 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 77 ∨ ¬ v 47 ∨ ¬ v 31 ∨ v 34 ∨ ¬ v 88 ∨ ¬ v 48 ∨ ¬ v 33 ∨ v 66 ∨ ¬ v 91 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b45 : ¬ v 45 := u4x2 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b47)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b52 : v 52 := u8x0 (d2062 v h) b63 b60 (neg2 b77) b45 (neg2 b47) (neg2 b88) b50
  have b79 : v 79 := u8x1 (d4037 v h) b50 (neg2 b47) (neg2 b88) (neg2 b48) (neg2 b31) (neg2 b33) b63
  have b54 : ¬ v 54 := u8x0 (d3351 v h) (neg2 b31) (neg2 b47) (neg2 b88) (neg2 b33) b78 b63 (neg2 b48)
  have b32 : ¬ v 32 := u5x2 (d2046 v h) (neg2 b79) (neg2 b91) (neg2 b88) (neg2 b31)
  have b56 : v 56 := u4x3 h.g6.c1257 b50 b54 b60
  have b35 : v 35 := u4x3 h.g5.c1002 b32 b66 b34
  exact u4x4 h.g2.c519 (neg2 b31) (neg2 b35) (neg2 b52) (neg2 b56)

theorem d4068 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u5x0 (d4061 v h) (neg2 b33) b66 b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b29 : ¬ v 29 := u5x0 (d3988 v h) (neg2 b33) b66 b8 b63
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b49 : ¬ v 49 := u5x0 (d4043 v h) (neg2 b33) b66 b8 b63
  have b48 : v 48 := u5x0 (d4051 v h) (neg2 b33) b66 b8 b63
  have b34 : ¬ v 34 := u7x0 (d4064 v h) (neg2 b88) (neg2 b48) b49 (neg2 b33) b8 b63
  have b31 : v 31 := u5x0 (d3350 v h) b34 (neg2 b88) b69 b63
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b47 : v 47 := u4x1 h.g6.c1149 b43 b60 b49
  have b45 : ¬ v 45 := u4x2 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b47)
  have b76 : ¬ v 76 := u4x2 h.g6.c1188 b45 b63 b49
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b12 : v 12 := u6x0 (d4066 v h) b43 (neg2 b33) b66 b8 b63
  have b50 : v 50 := u11x0 (d4067 v h) (neg2 b77) (neg2 b47) (neg2 b31) b34 (neg2 b88) (neg2 b48) (neg2 b33) b66 (neg2 b91) b63
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b68 : ¬ v 68 := u8x0 (d4047 v h) b55 b26 (neg2 b50) (neg2 b24) (neg2 b88) b59 b63
  have b53 : v 53 := u4x0 h.g7.c1324 b66 b55 b68
  have b32 : v 32 := u4x0 h.g5.c1000 b66 b34 b68
  have b54 : ¬ v 54 := u4x3 h.g3.c520 (neg2 b32) (neg2 b33) (neg2 b53)
  have b15 : ¬ v 15 := u4x0 h.g1.c360 (neg2 b18) (neg2 b50) (neg2 b53)
  have b19 : ¬ v 19 := u4x1 h.g1.c310 (neg2 b18) (neg2 b32) (neg2 b33)
  have b52 : ¬ v 52 := u4x2 h.g2.c516 (neg2 b31) (neg2 b32) (neg2 b53)
  have b65 : v 65 := u4x3 h.g7.c1315 b52 b54 b55
  exact u6x6 (d2106 v h) b19 b15 b59 (neg2 b91) (neg2 b18) (neg2 b65)

theorem d4069 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b29 : ¬ v 29 := u5x0 (d3988 v h) (neg2 b33) b66 b8 b63
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b49 : ¬ v 49 := u5x0 (d4043 v h) (neg2 b33) b66 b8 b63
  have b48 : v 48 := u5x0 (d4051 v h) (neg2 b33) b66 b8 b63
  have b89 : ¬ v 89 := u5x0 (d4061 v h) (neg2 b33) b66 b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b34 : ¬ v 34 := u7x0 (d4064 v h) (neg2 b88) (neg2 b48) b49 (neg2 b33) b8 b63
  have b31 : v 31 := u5x0 (d3350 v h) b34 (neg2 b88) b69 b63
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b43 : v 43 := u5x0 (d4068 v h) (neg2 b33) b66 b8 b63
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b68 : v 68 := u3x0 (d1870 v h) b12 b8
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  have b44 : ¬ v 44 := u5x2 (d4062 v h) b26 (neg2 b68) (neg2 b43) b59
  have b75 : ¬ v 75 := u4x3 (d2567 v h) (neg2 b67) b26 (neg2 b68)
  have b45 : ¬ v 45 := u6x3 (d2123 v h) (neg2 b33) (neg2 b24) b59 b61 (neg2 b31)
  have b47 : v 47 := u4x1 h.g6.c1176 b44 b59 b49
  have b76 : ¬ v 76 := u4x2 h.g6.c1188 b45 b63 b49
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b50 : v 50 := u11x0 (d4067 v h) (neg2 b77) (neg2 b47) (neg2 b31) b34 (neg2 b88) (neg2 b48) (neg2 b33) b66 (neg2 b91) b63
  have b55 : ¬ v 55 := u4x3 h.g3.c572 (neg2 b43) (neg2 b48) (neg2 b50)
  exact u8x8 (d4047 v h) (neg2 b68) b55 b26 (neg2 b50) (neg2 b24) (neg2 b88) b59 b63

theorem d4070 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 43 ∨ v 31 ∨ ¬ v 49 ∨ ¬ v 89 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b33 : ¬ v 33 := u4x0 (d4069 v h) b66 b8 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b70 : ¬ v 70 := u6x0 (d2732 v h) (neg2 b46) (neg2 b91) b31 (neg2 b49) b63
  have b29 : v 29 := u4x0 (d1680 v h) b33 b70 b60
  have b30 : v 30 := u4x0 (d2290 v h) b33 b70 b59
  have b12 : ¬ v 12 := u5x0 (d2215 v h) (neg2 b29) (neg2 b30) (neg2 b91) b60
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  have b5 : ¬ v 5 := u9x3 (d3974 v h) b12 b48 b61 (neg2 b49) b78 b66 b8 b63
  have b64 : v 64 := u5x2 (d2581 v h) (neg2 b29) (neg2 b89) b63 (neg2 b14)
  have b19 : v 19 := u6x0 (d2148 v h) (neg2 b30) (neg2 b64) b61 (neg2 b65) (neg2 b29)
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b47 : ¬ v 47 := u4x3 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b46)
  exact u4x4 h.g6.c1147 b43 b47 b60 b62

theorem d4071 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 48 ∨ v 43 ∨ ¬ v 49 ∨ ¬ v 89 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b61 : v 61 := u6x3 (d3976 v h) b47 b43 (neg2 b48) (neg2 b49) b8
  have b62 : v 62 := u4x3 h.g6.c1147 b43 b47 b60
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b6 : v 6 := u3x2 h.g7.c1414 (neg2 b89) (neg2 b61)
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  have b11 : ¬ v 11 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b12)
  have b7 : ¬ v 7 := u9x7 (d3363 v h) (neg2 b89) b59 (neg2 b49) b66 (neg2 b6) (neg2 b5) b63 (neg2 b48)
  exact u3x3 (d1853 v h) (neg2 b62) b7 b11

theorem d4072 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 14 ∨ ¬ v 47 ∨ v 31 ∨ ¬ v 49 ∨ ¬ v 89 ∨ v 33 ∨ ¬ v 91 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b70 : ¬ v 70 := u6x0 (d2732 v h) (neg2 b46) (neg2 b91) b31 (neg2 b49) b63
  have b29 : v 29 := u4x0 (d1680 v h) b33 b70 b60
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  have b64 : v 64 := u5x2 (d2581 v h) (neg2 b29) (neg2 b89) b63 (neg2 b14)
  have b19 : v 19 := u6x1 (d3037 v h) b35 b31 (neg2 b89) (neg2 b65) b63
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  exact u4x4 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b46) (neg2 b47)

theorem d4073 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 47 ∨ ¬ v 48 ∨ v 75 ∨ v 31 ∨ ¬ v 49 ∨ ¬ v 89 ∨ v 33 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b68 : v 68 := u3x0 (d1870 v h) b12 b8
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b46 : ¬ v 46 := u9x0 (d4072 v h) (neg2 b14) (neg2 b47) b31 (neg2 b49) (neg2 b89) b33 (neg2 b91) b63
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b45 : v 45 := u3x2 h.g7.c1418 (neg2 b89) (neg2 b77)
  have b27 : ¬ v 27 := u4x1 h.g2.c434 (neg2 b24) (neg2 b45) (neg2 b48)
  have b26 : ¬ v 26 := u4x1 h.g2.c433 (neg2 b24) (neg2 b45) (neg2 b47)
  have b23 : v 23 := u4x0 h.g4.c883 b26 b27 b61
  have b22 : v 22 := u4x0 h.g4.c851 b26 b60 (neg2 b68)
  have b62 : ¬ v 62 := u4x2 (d3819 v h) (neg2 b89) (neg2 b23) (neg2 b68)
  have b29 : ¬ v 29 := u4x2 h.g1.c379 (neg2 b22) (neg2 b23) (neg2 b30)
  exact u4x4 h.g5.c931 b29 b33 b60 b62

theorem d4074 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ ¬ v 12 ∨ v 33 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b29 : v 29 := u4x0 (d1680 v h) b33 b70 b60
  have b30 : v 30 := u4x0 (d2290 v h) b33 b70 b59
  exact u5x5 (d2215 v h) (neg2 b12) (neg2 b29) (neg2 b30) (neg2 b91) b60

theorem d4075 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 31 ∨ ¬ v 49 ∨ ¬ v 89 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b33 : ¬ v 33 := u4x0 (d4069 v h) b66 b8 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b48 : v 48 := u8x0 (d4070 v h) b43 b31 (neg2 b49) (neg2 b89) b66 b8 b63
  have b47 : v 47 := u8x0 (d4071 v h) (neg2 b48) b43 (neg2 b49) (neg2 b89) b66 b8 b63
  have b12 : v 12 := u10x0 (d4073 v h) (neg2 b47) (neg2 b48) b75 b31 (neg2 b49) (neg2 b89) b33 b8 b63
  have b70 : v 70 := u4x0 (d4074 v h) (neg2 b12) b33 b8
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b46 : ¬ v 46 := u6x1 (d2732 v h) (neg2 b70) (neg2 b91) b31 (neg2 b49) b63
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b45 : v 45 := u3x2 h.g7.c1418 (neg2 b89) (neg2 b77)
  have b6 : ¬ v 6 := u4x0 h.g1.c245 (neg2 b12) (neg2 b45) (neg2 b48)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b29 : ¬ v 29 := u5x1 (d2215 v h) (neg2 b12) (neg2 b30) (neg2 b91) b60
  have b7 : ¬ v 7 := u3x0 (d1779 v h) (neg2 b32) (neg2 b30)
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  have b11 : v 11 := u3x2 (d1853 v h) (neg2 b62) b7
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  exact u4x4 h.g0.c119 (neg2 b5) (neg2 b11) (neg2 b45) (neg2 b48)

theorem d4076 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 49 ∨ ¬ v 89 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b33 : ¬ v 33 := u4x0 (d4069 v h) b66 b8 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b43 : v 43 := u7x0 (d4075 v h) b31 (neg2 b49) (neg2 b89) b66 b8 b63
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b48 : ¬ v 48 := u4x3 (d3247 v h) (neg2 b43) (neg2 b49) b8
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b29 : ¬ v 29 := u6x0 (d2875 v h) (neg2 b12) (neg2 b43) (neg2 b49) b31 b63
  have b70 : v 70 := u4x0 (d4074 v h) (neg2 b12) b33 b8
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b46 : ¬ v 46 := u6x1 (d2732 v h) (neg2 b70) (neg2 b91) b31 (neg2 b49) b63
  have b68 : v 68 := u4x3 h.g6.c1216 b46 b66 b48
  have b75 : v 75 := u5x2 (d2163 v h) b46 (neg2 b91) b48 b66
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  have b61 : v 61 := u6x2 (d3892 v h) (neg2 b35) (neg2 b44) b8 (neg2 b49) b33
  have b52 : v 52 := u7x0 (d2872 v h) b78 (neg2 b32) (neg2 b35) (neg2 b91) (neg2 b89) b63
  have b54 : ¬ v 54 := u4x3 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b52)
  have b6 : v 6 := u3x2 h.g7.c1414 (neg2 b89) (neg2 b61)
  have b50 : ¬ v 50 := u3x2 (d1832 v h) (neg2 b52) (neg2 b6)
  have b79 : v 79 := u4x2 (d1672 v h) b50 b54 b60
  have b56 : v 56 := u5x0 (d2549 v h) b54 b59 b60 (neg2 b75)
  have b53 : v 53 := u3x2 h.g8.c1436 (neg2 b91) (neg2 b79)
  exact u4x4 h.g3.c522 (neg2 b32) (neg2 b35) (neg2 b53) (neg2 b56)

theorem d4077 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 89 ∨ v 33 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  have b12 : v 12 := u5x0 (d4015 v h) (neg2 b5) (neg2 b31) b8 b63
  have b7 : ¬ v 7 := u4x1 h.g0.c75 (neg2 b5) (neg2 b31) (neg2 b32)
  have b61 : v 61 := u4x3 h.g5.c961 b30 b33 (neg2 b70)
  have b11 : v 11 := u3x2 (d1853 v h) (neg2 b62) b7
  have b6 : v 6 := u3x2 h.g7.c1414 (neg2 b89) (neg2 b61)
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b11) (neg2 b6) (neg2 b12)

theorem d4078 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 43 ∨ v 49 ∨ ¬ v 89 ∨ v 33 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  have b47 : v 47 := u4x1 h.g6.c1149 b43 b60 b49
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b68 : v 68 := u3x0 (d1870 v h) b12 b8
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b5 : ¬ v 5 := u6x5 (d2679 v h) (neg2 b68) (neg2 b45) b49 (neg2 b89) b59
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b26 : ¬ v 26 := u4x1 h.g2.c433 (neg2 b24) (neg2 b45) (neg2 b47)
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b23 : v 23 := u4x0 h.g4.c878 b26 b59 (neg2 b68)
  have b22 : v 22 := u4x0 h.g4.c851 b26 b60 (neg2 b68)
  have b29 : v 29 := u4x0 h.g5.c931 b33 b60 b62
  exact u4x4 h.g1.c379 (neg2 b22) (neg2 b23) (neg2 b29) (neg2 b30)

theorem d4079 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 24 ∨ v 48 ∨ ¬ v 12 ∨ ¬ v 45 ∨ ¬ v 89 ∨ v 33 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b5 : ¬ v 5 := u6x0 (d2129 v h) (neg2 b24) b48 (neg2 b67) (neg2 b45) b61
  have b29 : ¬ v 29 := u5x1 (d2215 v h) (neg2 b12) (neg2 b30) (neg2 b91) b60
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  exact u4x4 h.g5.c931 b29 b33 b60 b62

theorem d4080 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 48 ∨ v 43 ∨ ¬ v 89 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b33 : ¬ v 33 := u4x0 (d4069 v h) b66 b8 b63
  have b31 : ¬ v 31 := u5x0 (d4077 v h) (neg2 b89) b33 b8 b63
  have b49 : ¬ v 49 := u6x1 (d4076 v h) b31 (neg2 b89) b66 b8 b63
  have b12 : v 12 := u7x0 (d4078 v h) b43 b49 (neg2 b89) b33 b8 b63
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  have b47 : v 47 := u4x1 h.g6.c1149 b43 b60 b49
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b26 : ¬ v 26 := u4x1 h.g2.c433 (neg2 b24) (neg2 b45) (neg2 b47)
  have b61 : v 61 := u8x0 (d4079 v h) (neg2 b24) b48 (neg2 b12) (neg2 b45) (neg2 b89) b33 b8
  have b6 : v 6 := u3x2 h.g7.c1414 (neg2 b89) (neg2 b61)
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  have b62 : v 62 := u4x3 h.g4.c853 b22 b26 (neg2 b67)
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  have b11 : v 11 := u8x1 (d3984 v h) b48 (neg2 b89) (neg2 b5) b49 b66 b59 b63
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b11) (neg2 b6) (neg2 b12)

theorem d4081 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ v 68 ∨ ¬ v 46 ∨ ¬ v 12 ∨ ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 89 ∨ v 33 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b70 : v 70 := u4x0 (d4074 v h) (neg2 b12) b33 b8
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b31 : ¬ v 31 := u5x0 (d4077 v h) (neg2 b89) b33 b8 b63
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b29 : ¬ v 29 := u5x1 (d2215 v h) (neg2 b12) (neg2 b30) (neg2 b91) b60
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  have b74 : ¬ v 74 := u6x0 (d2925 v h) b59 (neg2 b89) (neg2 b45) (neg2 b47) (neg2 b5)
  have b39 : v 39 := u5x0 (d2888 v h) b74 (neg2 b12) b68 (neg2 b91)
  have b42 : ¬ v 42 := u7x1 (d2663 v h) b31 (neg2 b39) (neg2 b91) (neg2 b89) b63 b69
  have b40 : ¬ v 40 := u4x1 h.g3.c541 (neg2 b39) (neg2 b46) (neg2 b47)
  have b37 : ¬ v 37 := u4x2 h.g2.c470 (neg2 b30) (neg2 b32) (neg2 b39)
  exact u4x4 h.g5.c1068 b37 b40 b59 b42

theorem d4082 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 6 ∨ v 68 ∨ ¬ v 46 ∨ ¬ v 12 ∨ ¬ v 45 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b55 : ¬ v 55 := u4x3 h.g1.c266 (neg2 b6) (neg2 b12) (neg2 b52)
  have b53 : ¬ v 53 := u4x3 h.g3.c579 (neg2 b45) (neg2 b46) (neg2 b52)
  exact u4x4 h.g7.c1324 b53 b66 b55 b68

theorem d4083 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 43 ∨ ¬ v 89 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b33 : ¬ v 33 := u4x0 (d4069 v h) b66 b8 b63
  have b31 : ¬ v 31 := u5x0 (d4077 v h) (neg2 b89) b33 b8 b63
  have b49 : ¬ v 49 := u6x1 (d4076 v h) b31 (neg2 b89) b66 b8 b63
  have b12 : v 12 := u7x0 (d4078 v h) b43 b49 (neg2 b89) b33 b8 b63
  have b70 : v 70 := u4x0 (d4074 v h) (neg2 b12) b33 b8
  have b35 : v 35 := u4x3 h.g5.c972 b31 b63 (neg2 b70)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  have b47 : v 47 := u4x1 h.g6.c1149 b43 b60 b49
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b24 : ¬ v 24 := u7x0 (d4080 v h) b48 b43 (neg2 b89) b66 b8 b63
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b30 : ¬ v 30 := u10x0 (d4081 v h) b68 (neg2 b46) (neg2 b12) (neg2 b45) (neg2 b47) (neg2 b89) b33 b8 b63
  have b61 : v 61 := u4x3 h.g5.c961 b30 b33 (neg2 b70)
  have b6 : v 6 := u3x2 h.g7.c1414 (neg2 b89) (neg2 b61)
  have b52 : ¬ v 52 := u7x0 (d4082 v h) (neg2 b6) b68 (neg2 b46) (neg2 b12) (neg2 b45) b66
  have b78 : v 78 := u7x1 (d2872 v h) b52 (neg2 b32) (neg2 b35) (neg2 b91) (neg2 b89) b63
  have b50 : v 50 := u2x1 (d1878 v h) (neg2 b78)
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b53 : v 53 := u4x0 h.g7.c1324 b66 b55 b68
  have b56 : v 56 := u4x3 h.g7.c1299 b52 b63 b55
  exact u4x4 h.g3.c522 (neg2 b32) (neg2 b35) (neg2 b53) (neg2 b56)

theorem d4084 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 89 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b33 : ¬ v 33 := u4x0 (d4069 v h) b66 b8 b63
  have b31 : ¬ v 31 := u5x0 (d4077 v h) (neg2 b89) b33 b8 b63
  have b49 : ¬ v 49 := u6x1 (d4076 v h) b31 (neg2 b89) b66 b8 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  have b12 : v 12 := u7x0 (d4078 v h) b43 b49 (neg2 b89) b33 b8 b63
  have b70 : v 70 := u4x0 (d4074 v h) (neg2 b12) b33 b8
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b48 : v 48 := u6x0 (d4083 v h) b43 (neg2 b89) b66 b8 b63
  have b6 : ¬ v 6 := u4x0 h.g1.c245 (neg2 b12) (neg2 b45) (neg2 b48)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b29 : ¬ v 29 := u5x1 (d2215 v h) (neg2 b12) (neg2 b30) (neg2 b91) b60
  have b7 : ¬ v 7 := u3x0 (d1779 v h) (neg2 b32) (neg2 b30)
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  have b11 : v 11 := u3x2 (d1853 v h) (neg2 b62) b7
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  exact u4x4 h.g0.c119 (neg2 b5) (neg2 b11) (neg2 b45) (neg2 b48)

theorem d4085 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 48 ∨ ¬ v 43 ∨ v 49 ∨ ¬ v 89 ∨ v 33 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b5 : ¬ v 5 := u6x5 (d2679 v h) (neg2 b68) (neg2 b45) b49 (neg2 b89) b59
  have b22 : ¬ v 22 := u4x0 h.g2.c422 (neg2 b24) (neg2 b43) (neg2 b45)
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b26 : v 26 := u4x1 h.g4.c851 b22 b60 (neg2 b68)
  have b29 : v 29 := u4x0 h.g5.c931 b33 b60 b62
  have b47 : ¬ v 47 := u4x3 h.g2.c433 (neg2 b24) (neg2 b26) (neg2 b45)
  exact u7x7 (d3920 v h) b47 b61 (neg2 b29) (neg2 b45) b49 b48 b33

theorem d4086 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 89 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b43 : v 43 := u5x0 (d4084 v h) (neg2 b89) b66 b8 b63
  have b33 : ¬ v 33 := u4x0 (d4069 v h) b66 b8 b63
  have b31 : ¬ v 31 := u5x0 (d4077 v h) (neg2 b89) b33 b8 b63
  have b49 : ¬ v 49 := u6x1 (d4076 v h) b31 (neg2 b89) b66 b8 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b68 : ¬ v 68 := u8x0 (d4085 v h) b48 (neg2 b43) b49 (neg2 b89) b33 b8 b63
  have b12 : v 12 := u3x1 (d1870 v h) b68 b8
  have b70 : v 70 := u4x0 (d4074 v h) (neg2 b12) b33 b8
  have b47 : ¬ v 47 := u10x5 (d4081 v h) (neg2 b30) b68 (neg2 b46) (neg2 b12) (neg2 b45) (neg2 b89) b33 b8 b63
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  exact u4x4 h.g2.c491 (neg2 b30) (neg2 b32) (neg2 b44) (neg2 b46)

theorem d4087 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b33 : ¬ v 33 := u4x0 (d4069 v h) b66 b8 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b31 : ¬ v 31 := u5x0 (d4077 v h) (neg2 b89) b33 b8 b63
  have b49 : ¬ v 49 := u6x1 (d4076 v h) b31 (neg2 b89) b66 b8 b63
  have b43 : v 43 := u5x0 (d4084 v h) (neg2 b89) b66 b8 b63
  have b48 : v 48 := u5x0 (d4086 v h) (neg2 b89) b66 b8 b63
  have b29 : ¬ v 29 := u5x1 (d3954 v h) (neg2 b43) b8 b63 (neg2 b48)
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b68 : v 68 := u3x0 (d1870 v h) b12 b8
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  have b23 : ¬ v 23 := u4x1 (d3819 v h) (neg2 b89) (neg2 b62) (neg2 b68)
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b45 : ¬ v 45 := u6x3 (d1596 v h) b59 b49 (neg2 b5) (neg2 b24) (neg2 b68)
  have b26 : v 26 := u4x1 h.g4.c877 b23 b59 b61
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b52 : ¬ v 52 := u6x0 (d2292 v h) (neg2 b26) b61 (neg2 b24) (neg2 b5) b59
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  exact u7x7 (d2872 v h) b52 b78 (neg2 b32) (neg2 b35) (neg2 b91) (neg2 b89) b63

theorem d4088 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 65 ∨ ¬ v 30 ∨ v 5 ∨ ¬ v 14 ∨ v 12 ∨ ¬ v 46 ∨ v 43 ∨ ¬ v 88 ∨ v 33 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b29 : v 29 := u4x0 (d1680 v h) b33 b70 b60
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  have b19 : v 19 := u5x1 (d2216 v h) (neg2 b65) (neg2 b64) (neg2 b30) (neg2 b29)
  have b34 : v 34 := u4x2 h.g5.c993 b31 b33 b35
  have b47 : ¬ v 47 := u4x3 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b46)
  have b44 : v 44 := u7x1 (d2778 v h) b47 b43 b12 (neg2 b88) b60 (neg2 b91)
  exact u6x6 (d2312 v h) (neg2 b30) (neg2 b29) (neg2 b34) b47 (neg2 b44) b5

theorem d4089 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 45 ∨ ¬ v 49 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b35 : ¬ v 35 := u4x1 h.g2.c498 (neg2 b31) (neg2 b45) (neg2 b49)
  exact u4x4 h.g5.c933 b29 b33 b60 b35

theorem d4090 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 43 ∨ ¬ v 49 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u4x0 (d4087 v h) b66 b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b33 : ¬ v 33 := u4x0 (d4069 v h) b66 b8 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b45 : v 45 := u5x0 (d2903 v h) b75 (neg2 b88) b63 b48
  have b31 : ¬ v 31 := u4x0 (d4089 v h) (neg2 b45) (neg2 b49) b33
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b29 : v 29 := u4x0 (d1680 v h) b33 b70 b60
  have b30 : v 30 := u4x0 (d2290 v h) b33 b70 b59
  have b12 : ¬ v 12 := u4x1 (d4074 v h) b70 b33 b8
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  have b5 : ¬ v 5 := u9x3 (d3974 v h) b12 b48 b61 (neg2 b49) b78 b66 b8 b63
  have b6 : ¬ v 6 := u6x2 (d3780 v h) (neg2 b14) b48 (neg2 b49) (neg2 b88) b63
  have b65 : ¬ v 65 := u11x1 (d4088 v h) b31 (neg2 b30) b5 (neg2 b14) b12 (neg2 b46) b43 (neg2 b88) b33 (neg2 b91)
  exact u3x3 (d1861 v h) b12 b65 b6

theorem d4091 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 52 ∨ v 61 ∨ ¬ v 24 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b26 : ¬ v 26 := u6x1 (d2292 v h) (neg2 b52) b61 (neg2 b24) (neg2 b5) b59
  exact u4x4 h.g4.c877 b23 b26 b59 b61

theorem d4092 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 31 ∨ v 12 ∨ v 43 ∨ ¬ v 49 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b33 : ¬ v 33 := u4x0 (d4069 v h) b66 b8 b63
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u4x0 (d4087 v h) b66 b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b29 : v 29 := u4x0 (d1680 v h) b33 b70 b60
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  have b34 : v 34 := u4x2 h.g5.c993 b31 b33 b35
  have b11 : ¬ v 11 := u3x0 (d1781 v h) (neg2 b30) (neg2 b34)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b48 : v 48 := u6x0 (d4090 v h) b43 (neg2 b49) b66 b8 b63
  have b47 : v 47 := u6x0 (d3976 v h) b43 (neg2 b48) b61 (neg2 b49) b8
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b52 : v 52 := u8x0 (d2062 v h) b63 b60 (neg2 b77) b45 (neg2 b47) (neg2 b88) b50
  have b5 : ¬ v 5 := u5x0 (d4091 v h) (neg2 b52) b61 (neg2 b24) b59
  have b62 : ¬ v 62 := u3x0 (d1844 v h) b5 b11
  have b65 : v 65 := u3x2 (d1843 v h) b5 b11
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  have b46 : ¬ v 46 := u11x6 (d4088 v h) b31 (neg2 b65) (neg2 b30) b5 (neg2 b14) b12 b43 (neg2 b88) b33 (neg2 b91)
  have b19 : v 19 := u5x1 (d2216 v h) (neg2 b65) (neg2 b64) (neg2 b30) (neg2 b29)
  have b55 : ¬ v 55 := u7x3 (d1676 v h) b43 b76 b46 b66 (neg2 b54) b60
  have b56 : ¬ v 56 := u4x3 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b54)
  have b53 : ¬ v 53 := u4x2 h.g1.c373 (neg2 b18) (neg2 b19) (neg2 b54)
  exact u4x4 h.g7.c1326 b53 b66 b55 b56

theorem d4093 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 12 ∨ v 43 ∨ ¬ v 49 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b48 : v 48 := u6x0 (d4090 v h) b43 (neg2 b49) b66 b8 b63
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  have b47 : v 47 := u6x0 (d3976 v h) b43 (neg2 b48) b61 (neg2 b49) b8
  have b33 : ¬ v 33 := u4x0 (d4069 v h) b66 b8 b63
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b68 : v 68 := u3x0 (d1870 v h) b12 b8
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u4x0 (d4087 v h) b66 b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b29 : v 29 := u4x0 (d1680 v h) b33 b70 b60
  have b45 : v 45 := u8x0 (d4092 v h) b31 b12 b43 (neg2 b49) b66 b8 b63
  have b27 : ¬ v 27 := u4x1 h.g2.c434 (neg2 b24) (neg2 b45) (neg2 b48)
  have b26 : ¬ v 26 := u4x1 h.g2.c433 (neg2 b24) (neg2 b45) (neg2 b47)
  have b23 : v 23 := u4x0 h.g4.c883 b26 b27 b61
  have b22 : v 22 := u4x0 h.g4.c851 b26 b60 (neg2 b68)
  exact u4x4 h.g1.c379 (neg2 b22) (neg2 b23) (neg2 b29) (neg2 b30)

theorem d4094 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 43 ∨ ¬ v 49 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b48 : v 48 := u6x0 (d4090 v h) b43 (neg2 b49) b66 b8 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u4x0 (d4087 v h) b66 b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b33 : ¬ v 33 := u4x0 (d4069 v h) b66 b8 b63
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b47 : v 47 := u6x0 (d3976 v h) b43 (neg2 b48) b61 (neg2 b49) b8
  have b31 : v 31 := u7x0 (d4093 v h) b12 b43 (neg2 b49) b66 b8 b63
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b5 : ¬ v 5 := u5x1 (d4015 v h) b12 (neg2 b31) b8 b63
  have b23 : ¬ v 23 := u4x0 h.g1.c385 (neg2 b24) (neg2 b30) (neg2 b31)
  have b45 : ¬ v 45 := u4x1 (d4089 v h) (neg2 b31) (neg2 b49) b33
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b26 : v 26 := u4x1 h.g4.c877 b23 b59 b61
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b56 : ¬ v 56 := u7x0 (d2897 v h) b59 (neg2 b30) (neg2 b35) b61 (neg2 b49) (neg2 b47)
  have b52 : ¬ v 52 := u7x0 (d2076 v h) (neg2 b26) (neg2 b30) b59 (neg2 b24) b61 (neg2 b31)
  have b46 : ¬ v 46 := u4x2 h.g2.c501 (neg2 b32) (neg2 b35) (neg2 b49)
  have b55 : v 55 := u4x2 h.g7.c1299 b52 b63 b56
  have b54 : ¬ v 54 := u7x5 (d1676 v h) b43 b76 b46 (neg2 b55) b66 b60
  have b51 : ¬ v 51 := u3x0 (d1799 v h) (neg2 b11) (neg2 b55)
  exact u4x4 h.g7.c1284 b51 b54 b59 b56

theorem d4096 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 19 ∨ ¬ v 47 ∨ ¬ v 48 ∨ ¬ v 49 ∨ ¬ v 18 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b42 : ¬ v 42 := u4x1 h.g3.c545 (neg2 b40) (neg2 b47) (neg2 b49)
  have b41 : ¬ v 41 := u4x1 h.g3.c544 (neg2 b40) (neg2 b47) (neg2 b48)
  have b39 : ¬ v 39 := u4x2 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b40)
  exact u4x4 h.g6.c1110 b39 b66 b41 b42

theorem d4097 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 72 ∨ ¬ v 35 ∨ ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 48 ∨ ¬ v 49 ∨ ¬ v 88 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b41 : ¬ v 41 := u4x0 h.g3.c546 (neg2 b42) (neg2 b48) (neg2 b49)
  have b38 : ¬ v 38 := u4x2 h.g2.c477 (neg2 b31) (neg2 b35) (neg2 b42)
  have b39 : ¬ v 39 := u4x2 h.g2.c480 (neg2 b32) (neg2 b35) (neg2 b42)
  have b74 : ¬ v 74 := u4x3 h.g6.c1109 b39 b66 b41
  have b73 : ¬ v 73 := u3x1 h.g7.c1409 (neg2 b88) b38
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d4098 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ ¬ v 26 ∨ ¬ v 77 ∨ ¬ v 47 ∨ ¬ v 35 ∨ v 45 ∨ ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 12 ∨ ¬ v 48 ∨ ¬ v 49 ∨ ¬ v 24 ∨ ¬ v 88 ∨ v 66 ∨ v 59 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b50 : v 50 := u8x7 (d2062 v h) b52 b63 b60 (neg2 b77) b45 (neg2 b47) (neg2 b88)
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b78 : v 78 := u5x4 (d1990 v h) b52 (neg2 b88) b55 b63
  have b51 : v 51 := u2x1 (d1884 v h) (neg2 b78)
  have b72 : ¬ v 72 := u2x1 (d1616 v h) (neg2 b78)
  have b42 : ¬ v 42 := u9x0 (d4097 v h) b72 (neg2 b35) (neg2 b31) (neg2 b32) (neg2 b48) (neg2 b49) (neg2 b88) b66
  have b40 : v 40 := u5x0 (d3994 v h) b42 (neg2 b51) (neg2 b50) b59
  have b41 : ¬ v 41 := u4x1 h.g3.c544 (neg2 b40) (neg2 b47) (neg2 b48)
  have b38 : ¬ v 38 := u4x2 h.g2.c412 (neg2 b24) (neg2 b26) (neg2 b40)
  exact u4x4 h.g5.c1083 b38 b63 b41 b42

theorem d4100 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 77 ∨ ¬ v 47 ∨ ¬ v 35 ∨ v 45 ∨ v 79 ∨ ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 12 ∨ ¬ v 48 ∨ ¬ v 49 ∨ ¬ v 24 ∨ ¬ v 88 ∨ v 66 ∨ v 59 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b52 : v 52 := u16x0 (d4098 v h) (neg2 b26) (neg2 b77) (neg2 b47) (neg2 b35) b45 (neg2 b31) (neg2 b32) (neg2 b12) (neg2 b48) (neg2 b49) (neg2 b24) (neg2 b88) b66 b59 b63
  have b53 : ¬ v 53 := u4x3 h.g2.c516 (neg2 b31) (neg2 b32) (neg2 b52)
  have b56 : ¬ v 56 := u4x3 h.g2.c519 (neg2 b31) (neg2 b35) (neg2 b52)
  have b54 : ¬ v 54 := u4x3 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b52)
  have b55 : v 55 := u4x2 h.g7.c1326 b53 b66 b56
  have b50 : v 50 := u4x0 (d1672 v h) b54 b79 b60
  exact u3x3 (d1835 v h) (neg2 b55) (neg2 b12) (neg2 b50)

theorem d4101 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 77 ∨ ¬ v 47 ∨ v 45 ∨ ¬ v 12 ∨ ¬ v 88 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b50 : v 50 := u8x7 (d2062 v h) b52 b63 b60 (neg2 b77) b45 (neg2 b47) (neg2 b88)
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g2.c442 (neg2 b22) (neg2 b23) (neg2 b50)
  have b78 : v 78 := u5x4 (d1990 v h) b52 (neg2 b88) b55 b63
  exact u2x2 (d1884 v h) (neg2 b78) b51

theorem d4102 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 49 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u4x0 (d4087 v h) b66 b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b33 : ¬ v 33 := u4x0 (d4069 v h) b66 b8 b63
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b48 : v 48 := u6x0 (d4090 v h) b43 (neg2 b49) b66 b8 b63
  have b12 : v 12 := u6x0 (d4094 v h) b43 (neg2 b49) b66 b8 b63
  have b70 : v 70 := u4x0 (d4074 v h) (neg2 b12) b33 b8
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b79 : ¬ v 79 := u5x0 (d2046 v h) (neg2 b91) (neg2 b32) (neg2 b88) (neg2 b31)
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b45 : ¬ v 45 := u4x1 (d4089 v h) (neg2 b31) (neg2 b49) b33
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b28 : ¬ v 28 := u4x1 h.g1.c393 (neg2 b24) (neg2 b31) (neg2 b35)
  have b46 : ¬ v 46 := u4x2 h.g2.c501 (neg2 b32) (neg2 b35) (neg2 b49)
  have b47 : v 47 := u4x3 (d2033 v h) b43 b60 b76
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b26 : ¬ v 26 := u16x0 (d4100 v h) (neg2 b77) (neg2 b47) (neg2 b35) b45 b79 (neg2 b31) (neg2 b32) (neg2 b12) (neg2 b48) (neg2 b49) (neg2 b24) (neg2 b88) b66 b59 b63
  have b23 : v 23 := u4x0 h.g4.c882 b26 (neg2 b67) b28
  have b22 : v 22 := u4x0 h.g4.c852 b26 b60 b28
  have b52 : v 52 := u9x0 (d4101 v h) (neg2 b22) (neg2 b23) (neg2 b77) (neg2 b47) b45 (neg2 b12) (neg2 b88) b63
  have b53 : ¬ v 53 := u4x3 h.g2.c516 (neg2 b31) (neg2 b32) (neg2 b52)
  have b56 : ¬ v 56 := u4x3 h.g2.c519 (neg2 b31) (neg2 b35) (neg2 b52)
  have b51 : ¬ v 51 := u4x2 h.g2.c448 (neg2 b23) (neg2 b24) (neg2 b52)
  have b55 : v 55 := u4x2 h.g7.c1326 b53 b66 b56
  have b54 : v 54 := u4x1 h.g7.c1284 b51 b59 b56
  exact u7x7 (d1676 v h) b43 b76 b46 (neg2 b55) b66 (neg2 b54) b60

theorem d4103 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 54 ∨ ¬ v 26 ∨ ¬ v 75 ∨ ¬ v 65 ∨ ¬ v 88 ∨ v 66 ∨ ¬ v 91 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b39 : ¬ v 39 := u5x1 (d2557 v h) (neg2 b65) (neg2 b64) (neg2 b40) (neg2 b75)
  have b41 : ¬ v 41 := u8x1 (d2229 v h) (neg2 b54) (neg2 b40) (neg2 b88) (neg2 b26) (neg2 b24) b78 b63
  have b73 : ¬ v 73 := u3x1 h.g8.c1434 (neg2 b91) b39
  have b74 : ¬ v 74 := u4x3 h.g6.c1109 b39 b66 b41
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d4104 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 41 ∨ v 72 ∨ v 66 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b73 : ¬ v 73 := u3x1 h.g8.c1434 (neg2 b91) b39
  have b74 : ¬ v 74 := u4x3 h.g6.c1109 b39 b66 b41
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d4105 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 72 ∨ ¬ v 35 ∨ ¬ v 31 ∨ ¬ v 32 ∨ v 66 ∨ ¬ v 91 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b39 : v 39 := u5x0 (d4104 v h) b41 b72 b66 (neg2 b91)
  have b38 : ¬ v 38 := u4x2 h.g2.c474 (neg2 b31) (neg2 b32) (neg2 b39)
  have b42 : ¬ v 42 := u4x3 h.g2.c480 (neg2 b32) (neg2 b35) (neg2 b39)
  exact u4x4 h.g5.c1083 b38 b63 b41 b42

theorem d4106 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u4x0 (d4087 v h) b66 b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b33 : ¬ v 33 := u4x0 (d4069 v h) b66 b8 b63
  have b43 : v 43 := u5x0 (d4102 v h) (neg2 b49) b66 b8 b63
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b48 : ¬ v 48 := u4x3 (d3247 v h) (neg2 b43) (neg2 b49) b8
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b70 : v 70 := u4x0 (d4074 v h) (neg2 b12) b33 b8
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b79 : ¬ v 79 := u5x0 (d2046 v h) (neg2 b91) (neg2 b32) (neg2 b88) (neg2 b31)
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b45 : ¬ v 45 := u4x1 (d4089 v h) (neg2 b31) (neg2 b49) b33
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b65 : v 65 := u4x3 h.g6.c1189 b45 b63 b48
  have b75 : v 75 := u5x1 (d2903 v h) b45 (neg2 b88) b63 b48
  have b28 : ¬ v 28 := u4x1 h.g1.c393 (neg2 b24) (neg2 b31) (neg2 b35)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b26 : v 26 := u4x1 (d2547 v h) b28 (neg2 b67) (neg2 b75)
  have b55 : v 55 := u8x1 (d2244 v h) b78 b63 b66 b79 (neg2 b32) (neg2 b31) (neg2 b88)
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b50 : ¬ v 50 := u3x2 (d1835 v h) (neg2 b55) (neg2 b12)
  have b54 : v 54 := u4x1 h.g6.c1256 b50 b60 (neg2 b80)
  have b40 : ¬ v 40 := u9x0 (d4103 v h) (neg2 b54) (neg2 b26) (neg2 b75) (neg2 b65) (neg2 b88) b66 (neg2 b91) b63
  have b41 : v 41 := u8x0 (d4105 v h) b72 (neg2 b35) (neg2 b31) (neg2 b32) b66 (neg2 b91) b63
  have b36 : ¬ v 36 := u3x2 (d1823 v h) (neg2 b41) (neg2 b12)
  have b42 : v 42 := u4x3 h.g5.c1041 b36 b40 b60
  have b74 : ¬ v 74 := u4x3 h.g5.c1040 b36 b40 b60
  have b38 : ¬ v 38 := u4x2 h.g2.c477 (neg2 b31) (neg2 b35) (neg2 b42)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  exact u3x3 h.g7.c1409 (neg2 b88) (neg2 b73) b38

theorem d4107 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 43 ∨ v 48 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b49 : ¬ v 49 := u4x0 (d4106 v h) b66 b8 b63
  have b47 : v 47 := u4x1 h.g6.c1149 b43 b60 b49
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u4x0 (d4087 v h) b66 b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b33 : ¬ v 33 := u4x0 (d4069 v h) b66 b8 b63
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b68 : v 68 := u3x0 (d1870 v h) b12 b8
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  have b5 : ¬ v 5 := u7x5 (d2904 v h) (neg2 b67) (neg2 b45) b61 (neg2 b68) b63 b48
  have b6 : ¬ v 6 := u6x3 (d1551 v h) (neg2 b24) (neg2 b47) (neg2 b45) b60 (neg2 b68)
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b31 : ¬ v 31 := u7x6 (d2116 v h) (neg2 b30) (neg2 b24) b59 b49 (neg2 b45) b61
  have b65 : ¬ v 65 := u11x1 (d4088 v h) b31 (neg2 b30) b5 (neg2 b14) b12 (neg2 b46) b43 (neg2 b88) b33 (neg2 b91)
  exact u3x3 (d1861 v h) b12 b65 b6

theorem d4108 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 45 ∨ ¬ v 46 ∨ ¬ v 88 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  exact u4x4 h.g2.c495 (neg2 b31) (neg2 b32) (neg2 b45) (neg2 b46)

theorem d4109 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b49 : ¬ v 49 := u4x0 (d4106 v h) b66 b8 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u4x0 (d4087 v h) b66 b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b33 : ¬ v 33 := u4x0 (d4069 v h) b66 b8 b63
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b70 : ¬ v 70 := u5x0 (d4108 v h) (neg2 b45) (neg2 b46) (neg2 b88) (neg2 b91)
  have b29 : v 29 := u4x0 (d1680 v h) b33 b70 b60
  have b12 : ¬ v 12 := u4x1 (d4074 v h) b70 b33 b8
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  have b43 : v 43 := u6x1 (d4107 v h) b12 b48 b66 b8 b63
  have b47 : v 47 := u7x0 (d3920 v h) b61 (neg2 b29) (neg2 b45) b49 b48 b33
  have b15 : ¬ v 15 := u4x0 h.g1.c339 (neg2 b18) (neg2 b43) (neg2 b46)
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b19 : ¬ v 19 := u4x1 h.g1.c352 (neg2 b18) (neg2 b46) (neg2 b47)
  have b65 : ¬ v 65 := u6x5 (d2106 v h) b19 b15 b59 (neg2 b91) (neg2 b18)
  exact u3x3 (d1861 v h) b12 b65 b6

theorem d4110 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 61 ∨ ¬ v 14 ∨ ¬ v 68 ∨ ¬ v 77 ∨ ¬ v 47 ∨ v 45 ∨ ¬ v 24 ∨ ¬ v 88 ∨ v 33 ∨ v 59 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b29 : v 29 := u4x0 (d1680 v h) b33 b70 b60
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  have b52 : v 52 := u8x0 (d2062 v h) b63 b60 (neg2 b77) b45 (neg2 b47) (neg2 b88) b50
  have b34 : v 34 := u4x2 h.g5.c993 b31 b33 b35
  have b5 : ¬ v 5 := u5x0 (d4091 v h) (neg2 b52) b61 (neg2 b24) b59
  have b11 : ¬ v 11 := u3x0 (d1781 v h) (neg2 b30) (neg2 b34)
  have b62 : ¬ v 62 := u3x0 (d1844 v h) b5 b11
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  have b26 : ¬ v 26 := u4x1 h.g2.c454 (neg2 b24) (neg2 b52) (neg2 b54)
  have b23 : v 23 := u4x0 h.g4.c878 b26 b59 (neg2 b68)
  have b22 : v 22 := u4x0 h.g4.c851 b26 b60 (neg2 b68)
  exact u4x4 h.g1.c379 (neg2 b22) (neg2 b23) (neg2 b29) (neg2 b30)

theorem d4111 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 43 ∨ v 45 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b49 : ¬ v 49 := u4x0 (d4106 v h) b66 b8 b63
  have b76 : ¬ v 76 := u4x2 h.g6.c1188 b45 b63 b49
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b47 : v 47 := u4x1 h.g6.c1149 b43 b60 b49
  have b48 : v 48 := u4x0 (d4109 v h) b66 b8 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u4x0 (d4087 v h) b66 b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b33 : ¬ v 33 := u4x0 (d4069 v h) b66 b8 b63
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b68 : v 68 := u3x0 (d1870 v h) b12 b8
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b31 : v 31 := u12x0 (d4110 v h) b61 (neg2 b14) (neg2 b68) (neg2 b77) (neg2 b47) b45 (neg2 b24) (neg2 b88) b33 b59 b63
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b5 : ¬ v 5 := u5x1 (d4015 v h) b12 (neg2 b31) b8 b63
  have b23 : ¬ v 23 := u4x0 h.g1.c385 (neg2 b24) (neg2 b30) (neg2 b31)
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b71 : ¬ v 71 := u4x3 h.g5.c932 b29 b33 b60
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b26 : v 26 := u4x1 h.g4.c877 b23 b59 b61
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b6 : ¬ v 6 := u5x2 (d1622 v h) (neg2 b35) b71 (neg2 b14) (neg2 b88)
  have b52 : ¬ v 52 := u7x0 (d2076 v h) (neg2 b26) (neg2 b30) b59 (neg2 b24) b61 (neg2 b31)
  have b44 : ¬ v 44 := u3x0 (d1793 v h) (neg2 b11) (neg2 b48)
  have b16 : ¬ v 16 := u4x0 h.g1.c302 (neg2 b18) (neg2 b30) (neg2 b32)
  have b65 : v 65 := u3x1 (d1861 v h) b12 b6
  have b50 : v 50 := u8x7 (d2062 v h) b52 b63 b60 (neg2 b77) b45 (neg2 b47) (neg2 b88)
  have b46 : ¬ v 46 := u9x4 (d1530 v h) b59 b6 b45 b16 b44 (neg2 b65) b87 (neg2 b18)
  have b56 : ¬ v 56 := u3x0 (d1836 v h) (neg2 b14) (neg2 b50)
  have b55 : v 55 := u4x2 h.g7.c1299 b52 b63 b56
  have b54 : ¬ v 54 := u7x5 (d1676 v h) b43 b76 b46 (neg2 b55) b66 b60
  have b51 : ¬ v 51 := u3x0 (d1799 v h) (neg2 b11) (neg2 b55)
  exact u4x4 h.g7.c1284 b51 b54 b59 b56

theorem d4113 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 43 ∨ v 45 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b33 : ¬ v 33 := u4x0 (d4069 v h) b66 b8 b63
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u4x0 (d4087 v h) b66 b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b12 : v 12 := u6x0 (d4111 v h) b43 b45 b66 b8 b63
  have b70 : v 70 := u4x0 (d4074 v h) (neg2 b12) b33 b8
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b49 : ¬ v 49 := u4x0 (d4106 v h) b66 b8 b63
  have b76 : ¬ v 76 := u4x2 h.g6.c1188 b45 b63 b49
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b47 : v 47 := u4x1 h.g6.c1149 b43 b60 b49
  have b48 : v 48 := u4x0 (d4109 v h) b66 b8 b63
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b50 : v 50 := u8x7 (d2062 v h) b52 b63 b60 (neg2 b77) b45 (neg2 b47) (neg2 b88)
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b78 : v 78 := u5x4 (d1990 v h) b52 (neg2 b88) b55 b63
  have b51 : v 51 := u2x1 (d1884 v h) (neg2 b78)
  have b72 : ¬ v 72 := u2x1 (d1616 v h) (neg2 b78)
  have b41 : v 41 := u8x0 (d4105 v h) b72 (neg2 b35) (neg2 b31) (neg2 b32) b66 (neg2 b91) b63
  have b40 : ¬ v 40 := u4x0 h.g3.c544 (neg2 b41) (neg2 b47) (neg2 b48)
  have b36 : ¬ v 36 := u3x2 (d1823 v h) (neg2 b41) (neg2 b12)
  have b42 : v 42 := u5x1 (d3994 v h) b40 (neg2 b51) (neg2 b50) b59
  have b74 : ¬ v 74 := u4x3 h.g5.c1040 b36 b40 b60
  have b38 : ¬ v 38 := u4x2 h.g2.c477 (neg2 b31) (neg2 b35) (neg2 b42)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  exact u3x3 h.g7.c1409 (neg2 b88) (neg2 b73) b38

theorem d4114 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 45 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b48 : v 48 := u4x0 (d4109 v h) b66 b8 b63
  have b49 : ¬ v 49 := u4x0 (d4106 v h) b66 b8 b63
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u4x0 (d4087 v h) b66 b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b33 : ¬ v 33 := u4x0 (d4069 v h) b66 b8 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b47 : v 47 := u4x1 h.g6.c1149 b43 b60 b49
  have b12 : v 12 := u6x0 (d4111 v h) b43 b45 b66 b8 b63
  have b70 : v 70 := u4x0 (d4074 v h) (neg2 b12) b33 b8
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b79 : ¬ v 79 := u5x0 (d2046 v h) (neg2 b91) (neg2 b32) (neg2 b88) (neg2 b31)
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b52 : v 52 := u6x0 (d4113 v h) b43 b45 b66 b8 b63
  have b53 : ¬ v 53 := u4x3 h.g2.c516 (neg2 b31) (neg2 b32) (neg2 b52)
  have b56 : ¬ v 56 := u4x3 h.g2.c519 (neg2 b31) (neg2 b35) (neg2 b52)
  have b55 : v 55 := u4x2 h.g7.c1326 b53 b66 b56
  have b50 : ¬ v 50 := u3x2 (d1835 v h) (neg2 b55) (neg2 b12)
  have b54 : ¬ v 54 := u4x2 h.g3.c586 (neg2 b47) (neg2 b48) (neg2 b55)
  exact u6x6 (d2257 v h) b50 b79 (neg2 b32) (neg2 b70) b54 (neg2 b88)

theorem d4115 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b48 : v 48 := u4x0 (d4109 v h) b66 b8 b63
  have b49 : ¬ v 49 := u4x0 (d4106 v h) b66 b8 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u4x0 (d4087 v h) b66 b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b33 : ¬ v 33 := u4x0 (d4069 v h) b66 b8 b63
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b76 : ¬ v 76 := u4x2 h.g6.c1188 b45 b63 b49
  have b43 : v 43 := u5x0 (d4114 v h) b45 b66 b8 b63
  have b29 : ¬ v 29 := u5x1 (d3954 v h) (neg2 b43) b8 b63 (neg2 b48)
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b5 : ¬ v 5 := u5x3 (d2638 v h) (neg2 b31) (neg2 b24) b59 b61
  have b23 : ¬ v 23 := u4x0 h.g1.c385 (neg2 b24) (neg2 b30) (neg2 b31)
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  have b26 : v 26 := u4x1 h.g4.c877 b23 b59 b61
  have b44 : ¬ v 44 := u3x0 (d1793 v h) (neg2 b11) (neg2 b48)
  have b52 : ¬ v 52 := u7x0 (d2076 v h) (neg2 b26) (neg2 b30) b59 (neg2 b24) b61 (neg2 b31)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b47 : v 47 := u4x1 h.g6.c1176 b44 b59 b49
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b50 : v 50 := u8x7 (d2062 v h) b52 b63 b60 (neg2 b77) b45 (neg2 b47) (neg2 b88)
  have b55 : ¬ v 55 := u4x3 h.g3.c572 (neg2 b43) (neg2 b48) (neg2 b50)
  have b56 : ¬ v 56 := u3x0 (d1836 v h) (neg2 b14) (neg2 b50)
  exact u4x4 h.g7.c1299 b52 b63 b55 b56

theorem d4116 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 26 ∨ ¬ v 45 ∨ v 49 ∨ ¬ v 88 ∨ v 33 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b68 : v 68 := u3x0 (d1870 v h) b12 b8
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  have b23 : v 23 := u4x0 h.g4.c878 b26 b59 (neg2 b68)
  have b22 : v 22 := u4x0 h.g4.c851 b26 b60 (neg2 b68)
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b31 : ¬ v 31 := u7x6 (d2116 v h) (neg2 b30) (neg2 b24) b59 b49 (neg2 b45) b61
  have b29 : ¬ v 29 := u4x2 h.g1.c379 (neg2 b22) (neg2 b23) (neg2 b30)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  exact u4x4 (d1680 v h) b29 b33 b70 b60

theorem d4117 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 79 ∨ ¬ v 32 ∨ ¬ v 70 ∨ ¬ v 47 ∨ ¬ v 48 ∨ ¬ v 88 ∨ v 66 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b54 : v 54 := u6x4 (d2257 v h) b50 b79 (neg2 b32) (neg2 b70) (neg2 b88)
  have b55 : v 55 := u8x1 (d2244 v h) b78 b63 b66 b79 (neg2 b32) (neg2 b31) (neg2 b88)
  exact u4x4 h.g3.c586 (neg2 b47) (neg2 b48) (neg2 b54) (neg2 b55)

theorem d4118 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b45 : v 45 := u4x0 (d4115 v h) b66 b8 b63
  have b48 : v 48 := u4x0 (d4109 v h) b66 b8 b63
  have b49 : ¬ v 49 := u4x0 (d4106 v h) b66 b8 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u4x0 (d4087 v h) b66 b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b33 : ¬ v 33 := u4x0 (d4069 v h) b66 b8 b63
  have b26 : ¬ v 26 := u4x1 h.g2.c433 (neg2 b24) (neg2 b45) (neg2 b47)
  have b12 : v 12 := u7x0 (d4116 v h) b26 (neg2 b45) b49 (neg2 b88) b33 b8
  have b70 : v 70 := u4x0 (d4074 v h) (neg2 b12) b33 b8
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b79 : ¬ v 79 := u5x0 (d2046 v h) (neg2 b91) (neg2 b32) (neg2 b88) (neg2 b31)
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b28 : ¬ v 28 := u4x1 h.g1.c393 (neg2 b24) (neg2 b31) (neg2 b35)
  have b23 : v 23 := u4x0 h.g4.c882 b26 (neg2 b67) b28
  have b22 : v 22 := u4x0 h.g4.c852 b26 b60 b28
  have b50 : v 50 := u9x0 (d4117 v h) b79 (neg2 b32) (neg2 b70) (neg2 b47) (neg2 b48) (neg2 b88) b66 b63
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g2.c442 (neg2 b22) (neg2 b23) (neg2 b50)
  have b78 : ¬ v 78 := u2x0 (d1884 v h) b51
  have b52 : ¬ v 52 := u4x3 h.g2.c443 (neg2 b22) (neg2 b24) (neg2 b50)
  exact u5x5 (d1990 v h) b52 (neg2 b88) b55 b63 b78

theorem d4119 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b33 : ¬ v 33 := u4x0 (d4069 v h) b66 b8 b63
  have b49 : ¬ v 49 := u4x0 (d4106 v h) b66 b8 b63
  have b48 : v 48 := u4x0 (d4109 v h) b66 b8 b63
  have b45 : v 45 := u4x0 (d4115 v h) b66 b8 b63
  have b47 : ¬ v 47 := u4x0 (d4118 v h) b66 b8 b63
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b29 : ¬ v 29 := u5x1 (d3954 v h) (neg2 b43) b8 b63 (neg2 b48)
  have b11 : ¬ v 11 := u3x1 (d1793 v h) (neg2 b44) (neg2 b48)
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  exact u3x3 (d1844 v h) (neg2 b62) b5 b11

theorem d4120 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 45 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b66 : v 66 := u3x0 (d4119 v h) b8 b63
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b49 : v 49 := u5x2 (d2007 v h) b45 b75 (neg2 b89) b63
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b31 : v 31 := u7x0 (d3402 v h) (neg2 b46) (neg2 b89) (neg2 b91) (neg2 b49) b69 b63
  have b52 : v 52 := u7x0 (d2089 v h) b63 (neg2 b49) (neg2 b46) (neg2 b91) (neg2 b89) b78
  have b33 : v 33 := u5x2 (d4077 v h) (neg2 b31) (neg2 b89) b8 b63
  have b54 : ¬ v 54 := u4x3 h.g2.c517 (neg2 b31) (neg2 b33) (neg2 b52)
  have b50 : v 50 := u8x0 (d4024 v h) (neg2 b89) (neg2 b46) (neg2 b31) (neg2 b49) (neg2 b33) (neg2 b91) b63
  have b51 : ¬ v 51 := u3x2 (d2269 v h) (neg2 b66) (neg2 b50)
  have b6 : ¬ v 6 := u3x1 (d1832 v h) (neg2 b52) (neg2 b50)
  have b61 : v 61 := u4x3 h.g6.c1282 b51 b54 b59
  exact u3x3 h.g7.c1414 (neg2 b89) (neg2 b61) b6

theorem d4121 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 47 ∨ ¬ v 33 ∨ v 45 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b66 : v 66 := u3x0 (d4119 v h) b8 b63
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u4x0 (d4120 v h) b45 b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b48 : v 48 := u5x4 (d2903 v h) b45 b75 (neg2 b88) b63
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b31 : v 31 := u5x0 (d3350 v h) b34 (neg2 b88) b69 b63
  have b54 : ¬ v 54 := u7x1 (d3404 v h) (neg2 b33) (neg2 b47) (neg2 b88) (neg2 b66) b63 (neg2 b48)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b50 : v 50 := u11x0 (d4065 v h) (neg2 b23) b61 (neg2 b77) (neg2 b47) (neg2 b31) (neg2 b24) (neg2 b88) (neg2 b48) (neg2 b33) b63
  have b51 : v 51 := u4x0 h.g6.c1282 b54 b59 b61
  exact u3x3 (d2269 v h) (neg2 b66) (neg2 b50) (neg2 b51)

theorem d4123 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 40 ∨ v 41 ∨ v 72 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b73 : ¬ v 73 := u3x1 h.g8.c1434 (neg2 b91) b39
  have b74 : ¬ v 74 := u4x3 h.g6.c1127 b39 b40 b41
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d4126 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 41 ∨ ¬ v 88 ∨ v 72 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b73 : ¬ v 73 := u3x1 h.g7.c1409 (neg2 b88) b38
  have b74 : ¬ v 74 := u4x3 h.g5.c1082 b38 b63 b41
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d4127 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 53 ∨ ¬ v 52 ∨ ¬ v 31 ∨ ¬ v 33 ∨ ¬ v 88 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b66 : v 66 := u3x0 (d4119 v h) b8 b63
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b38 : v 38 := u5x0 (d4126 v h) b41 (neg2 b88) b72 b63
  have b40 : ¬ v 40 := u4x3 h.g2.c475 (neg2 b31) (neg2 b33) (neg2 b38)
  have b39 : ¬ v 39 := u4x1 h.g3.c558 (neg2 b38) (neg2 b52) (neg2 b53)
  exact u5x5 (d4123 v h) b39 b40 b41 b72 (neg2 b91)

theorem d4128 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 33 ∨ v 45 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b66 : v 66 := u3x0 (d4119 v h) b8 b63
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u4x0 (d4120 v h) b45 b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b48 : v 48 := u5x4 (d2903 v h) b45 b75 (neg2 b88) b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b54 : ¬ v 54 := u7x1 (d3404 v h) (neg2 b33) (neg2 b47) (neg2 b88) (neg2 b66) b63 (neg2 b48)
  have b31 : v 31 := u5x0 (d3350 v h) b34 (neg2 b88) b69 b63
  have b61 : v 61 := u6x0 (d4121 v h) (neg2 b47) (neg2 b33) b45 b8 b63
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b52 : v 52 := u9x0 (d4101 v h) (neg2 b22) (neg2 b23) (neg2 b77) (neg2 b47) b45 (neg2 b12) (neg2 b88) b63
  have b51 : ¬ v 51 := u4x2 h.g2.c448 (neg2 b23) (neg2 b24) (neg2 b52)
  have b50 : ¬ v 50 := u4x2 h.g2.c443 (neg2 b22) (neg2 b24) (neg2 b52)
  have b56 : v 56 := u4x3 h.g7.c1284 b51 b54 b59
  have b79 : v 79 := u8x1 (d4037 v h) b50 (neg2 b47) (neg2 b88) (neg2 b48) (neg2 b31) (neg2 b33) b63
  have b53 : v 53 := u3x2 h.g8.c1436 (neg2 b91) (neg2 b79)
  have b41 : v 41 := u8x0 (d4127 v h) (neg2 b53) (neg2 b52) (neg2 b31) (neg2 b33) (neg2 b88) b8 b63
  have b40 : ¬ v 40 := u4x0 h.g3.c544 (neg2 b41) (neg2 b47) (neg2 b48)
  have b36 : ¬ v 36 := u3x2 (d1823 v h) (neg2 b41) (neg2 b12)
  have b42 : v 42 := u4x3 h.g5.c1041 b36 b40 b60
  have b74 : ¬ v 74 := u4x3 h.g5.c1040 b36 b40 b60
  have b39 : ¬ v 39 := u4x0 h.g3.c564 (neg2 b42) (neg2 b53) (neg2 b56)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  exact u3x3 h.g8.c1434 (neg2 b91) (neg2 b73) b39

theorem d4129 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 6 ∨ v 76 ∨ v 45 ∨ ¬ v 66 ∨ v 59 ∨ v 87 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b43 : v 43 := u4x0 (d2033 v h) b60 b76 b47
  have b44 : v 44 := u6x5 (d1517 v h) b59 b45 b6 b47 b87
  exact u3x3 (d2318 v h) (neg2 b66) (neg2 b43) (neg2 b44)

theorem d4130 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 54 ∨ ¬ v 52 ∨ ¬ v 31 ∨ ¬ v 35 ∨ ¬ v 24 ∨ ¬ v 22 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b36 : ¬ v 36 := u4x2 h.g2.c401 (neg2 b22) (neg2 b24) (neg2 b38)
  have b42 : ¬ v 42 := u4x3 h.g2.c477 (neg2 b31) (neg2 b35) (neg2 b38)
  have b40 : ¬ v 40 := u4x1 h.g3.c559 (neg2 b38) (neg2 b52) (neg2 b54)
  exact u4x4 h.g5.c1041 b36 b40 b60 b42

theorem d4131 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b66 : v 66 := u3x0 (d4119 v h) b8 b63
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u4x0 (d4120 v h) b45 b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b48 : v 48 := u5x4 (d2903 v h) b45 b75 (neg2 b88) b63
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b6 : ¬ v 6 := u3x2 (d1808 v h) (neg2 b22) (neg2 b24)
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b47 : v 47 := u7x0 (d4129 v h) b6 b76 b45 (neg2 b66) b59 b87
  have b33 : ¬ v 33 := u5x1 (d4128 v h) (neg2 b47) b45 b8 b63
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b79 : ¬ v 79 := u5x0 (d2046 v h) (neg2 b91) (neg2 b32) (neg2 b88) (neg2 b31)
  have b30 : ¬ v 30 := u4x2 h.g1.c385 (neg2 b23) (neg2 b24) (neg2 b31)
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b61 : v 61 := u4x3 h.g5.c958 b30 b33 b59
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b52 : v 52 := u9x0 (d4101 v h) (neg2 b22) (neg2 b23) (neg2 b77) (neg2 b47) b45 (neg2 b12) (neg2 b88) b63
  have b51 : ¬ v 51 := u4x2 h.g2.c448 (neg2 b23) (neg2 b24) (neg2 b52)
  have b54 : v 54 := u4x1 h.g6.c1283 b51 b59 (neg2 b80)
  have b38 : ¬ v 38 := u7x0 (d4130 v h) (neg2 b54) (neg2 b52) (neg2 b31) (neg2 b35) (neg2 b24) (neg2 b22)
  have b73 : ¬ v 73 := u3x1 h.g7.c1409 (neg2 b88) b38
  have b41 : v 41 := u5x1 (d4126 v h) b38 (neg2 b88) b72 b63
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b40 : ¬ v 40 := u4x0 h.g3.c544 (neg2 b41) (neg2 b47) (neg2 b48)
  have b36 : ¬ v 36 := u3x2 (d1823 v h) (neg2 b41) (neg2 b12)
  exact u4x4 h.g5.c1040 b36 b40 b60 (neg2 b74)

theorem d4132 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 47 ∨ ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  have b49 : v 49 := u4x3 h.g6.c1149 b43 b47 b60
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  exact u4x4 h.g2.c501 (neg2 b32) (neg2 b35) (neg2 b46) (neg2 b49)

theorem d4133 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 89 ∨ ¬ v 45 ∨ ¬ v 66 ∨ ¬ v 91 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b43 : v 43 := u5x0 (d4132 v h) b47 (neg2 b32) (neg2 b35) (neg2 b91)
  have b44 : ¬ v 44 := u3x2 (d2318 v h) (neg2 b66) (neg2 b43)
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b61 : v 61 := u4x3 h.g6.c1174 b44 b47 b59
  exact u3x3 h.g7.c1414 (neg2 b89) (neg2 b61) b6

theorem d4134 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 33 ∨ ¬ v 89 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b45 : v 45 := u3x0 (d4131 v h) b8 b63
  have b66 : v 66 := u3x0 (d4119 v h) b8 b63
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b52 : v 52 := u7x0 (d2872 v h) b78 (neg2 b32) (neg2 b35) (neg2 b91) (neg2 b89) b63
  have b47 : v 47 := u8x0 (d4133 v h) (neg2 b32) (neg2 b35) (neg2 b89) (neg2 b45) (neg2 b66) (neg2 b91) b59
  have b54 : ¬ v 54 := u8x0 (d2008 v h) (neg2 b45) (neg2 b47) (neg2 b33) (neg2 b89) (neg2 b35) b63 b78
  have b50 : v 50 := u9x0 (d4052 v h) (neg2 b45) (neg2 b47) (neg2 b32) (neg2 b35) (neg2 b89) (neg2 b33) (neg2 b91) b63
  have b51 : ¬ v 51 := u3x2 (d2269 v h) (neg2 b66) (neg2 b50)
  have b6 : ¬ v 6 := u3x1 (d1832 v h) (neg2 b52) (neg2 b50)
  have b61 : v 61 := u4x3 h.g6.c1282 b51 b54 b59
  exact u3x3 h.g7.c1414 (neg2 b89) (neg2 b61) b6

theorem d4135 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 33 ∨ ¬ v 89 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b66 : v 66 := u3x0 (d4119 v h) b8 b63
  have b45 : v 45 := u3x0 (d4131 v h) b8 b63
  have b31 : v 31 := u5x0 (d4134 v h) (neg2 b33) (neg2 b89) b8 b63
  have b47 : ¬ v 47 := u4x3 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b45)
  have b68 : ¬ v 68 := u4x3 (d3811 v h) (neg2 b89) (neg2 b66) b47
  have b12 : v 12 := u3x1 (d1870 v h) b68 b8
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  have b49 : v 49 := u4x3 h.g6.c1149 b43 b47 b60
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b52 : v 52 := u7x0 (d2089 v h) b63 (neg2 b49) (neg2 b46) (neg2 b91) (neg2 b89) b78
  have b50 : v 50 := u8x0 (d4024 v h) (neg2 b89) (neg2 b46) (neg2 b31) (neg2 b49) (neg2 b33) (neg2 b91) b63
  have b53 : ¬ v 53 := u4x3 h.g3.c579 (neg2 b45) (neg2 b46) (neg2 b52)
  have b54 : ¬ v 54 := u4x3 h.g2.c517 (neg2 b31) (neg2 b33) (neg2 b52)
  have b56 : ¬ v 56 := u4x3 h.g3.c582 (neg2 b45) (neg2 b49) (neg2 b52)
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  exact u4x4 h.g7.c1344 b53 b54 b55 b56

theorem d4136 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 89 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b45 : v 45 := u3x0 (d4131 v h) b8 b63
  have b66 : v 66 := u3x0 (d4119 v h) b8 b63
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b31 : v 31 := u5x0 (d4134 v h) (neg2 b33) (neg2 b89) b8 b63
  have b47 : ¬ v 47 := u4x3 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b45)
  have b43 : v 43 := u5x0 (d4135 v h) (neg2 b33) (neg2 b89) b8 b63
  have b44 : ¬ v 44 := u3x2 (d2318 v h) (neg2 b66) (neg2 b43)
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b61 : v 61 := u4x3 h.g6.c1174 b44 b47 b59
  exact u3x3 h.g7.c1414 (neg2 b89) (neg2 b61) b6

theorem d4137 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b45 : v 45 := u3x0 (d4131 v h) b8 b63
  have b66 : v 66 := u3x0 (d4119 v h) b8 b63
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b33 : ¬ v 33 := u4x0 (d4136 v h) (neg2 b89) b8 b63
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  have b68 : ¬ v 68 := u4x3 (d3819 v h) (neg2 b89) (neg2 b23) (neg2 b62)
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b12 : v 12 := u3x1 (d1870 v h) b68 b8
  have b52 : v 52 := u7x0 (d2872 v h) b78 (neg2 b32) (neg2 b35) (neg2 b91) (neg2 b89) b63
  have b47 : v 47 := u8x0 (d4133 v h) (neg2 b32) (neg2 b35) (neg2 b89) (neg2 b45) (neg2 b66) (neg2 b91) b59
  have b51 : ¬ v 51 := u3x2 (d1796 v h) (neg2 b5) (neg2 b52)
  have b54 : ¬ v 54 := u4x3 h.g3.c580 (neg2 b45) (neg2 b47) (neg2 b52)
  have b7 : ¬ v 7 := u9x6 (d2926 v h) (neg2 b89) b69 b24 (neg2 b45) b63 (neg2 b47) (neg2 b5) b8
  have b61 : v 61 := u4x3 h.g6.c1282 b51 b54 b59
  have b11 : v 11 := u3x2 (d1853 v h) (neg2 b62) b7
  have b6 : v 6 := u3x2 h.g7.c1414 (neg2 b89) (neg2 b61)
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b11) (neg2 b6) (neg2 b12)

theorem d4138 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ ¬ v 34 ∨ ¬ v 12 ∨ ¬ v 33 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u3x0 (d4137 v h) b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b66 : v 66 := u3x0 (d4119 v h) b8 b63
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b50 : v 50 := u6x0 (d4012 v h) b52 (neg2 b88) (neg2 b34) (neg2 b33) b63
  have b55 : v 55 := u5x2 (d1990 v h) b52 (neg2 b88) b63 b78
  exact u3x3 (d1835 v h) (neg2 b55) (neg2 b12) (neg2 b50)

theorem d4139 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 52 ∨ v 47 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b66 : v 66 := u3x0 (d4119 v h) b8 b63
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b45 : v 45 := u3x0 (d4131 v h) b8 b63
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u3x0 (d4137 v h) b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b43 : ¬ v 43 := u4x2 h.g2.c422 (neg2 b22) (neg2 b24) (neg2 b45)
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b79 : ¬ v 79 := u5x0 (d2182 v h) (neg2 b45) (neg2 b88) (neg2 b91) (neg2 b46)
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b51 : ¬ v 51 := u4x2 h.g2.c448 (neg2 b23) (neg2 b24) (neg2 b52)
  have b54 : v 54 := u4x1 h.g6.c1283 b51 b59 (neg2 b80)
  have b49 : v 49 := u4x3 h.g6.c1149 b43 b47 b60
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b38 : v 38 := u5x0 (d4126 v h) b41 (neg2 b88) b72 b63
  have b39 : ¬ v 39 := u4x1 h.g3.c537 (neg2 b38) (neg2 b45) (neg2 b46)
  have b42 : ¬ v 42 := u4x1 h.g3.c540 (neg2 b38) (neg2 b45) (neg2 b49)
  have b40 : ¬ v 40 := u4x1 h.g3.c559 (neg2 b38) (neg2 b52) (neg2 b54)
  exact u4x4 h.g6.c1128 b39 b40 b41 b42

theorem d4140 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 47 ∨ ¬ v 33 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u3x0 (d4137 v h) b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b45 : v 45 := u3x0 (d4131 v h) b8 b63
  have b66 : v 66 := u3x0 (d4119 v h) b8 b63
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b44 : ¬ v 44 := u4x2 h.g2.c427 (neg2 b23) (neg2 b24) (neg2 b45)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b43 : ¬ v 43 := u4x2 h.g2.c422 (neg2 b22) (neg2 b24) (neg2 b45)
  have b12 : v 12 := u7x3 (d2778 v h) b47 b44 b43 (neg2 b88) b60 (neg2 b91)
  have b49 : v 49 := u4x3 h.g6.c1149 b43 b47 b60
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b52 : v 52 := u6x0 (d4138 v h) (neg2 b34) (neg2 b12) (neg2 b33) b8 b63
  have b41 : v 41 := u5x0 (d4139 v h) (neg2 b52) b47 b8 b63
  have b40 : ¬ v 40 := u4x2 h.g2.c481 (neg2 b33) (neg2 b34) (neg2 b41)
  have b36 : ¬ v 36 := u3x2 (d1823 v h) (neg2 b41) (neg2 b12)
  have b42 : v 42 := u4x3 h.g5.c1041 b36 b40 b60
  have b74 : ¬ v 74 := u4x3 h.g5.c1040 b36 b40 b60
  have b73 : ¬ v 73 := u5x1 (d1566 v h) (neg2 b88) (neg2 b76) (neg2 b42) (neg2 b49)
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d4141 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 47 ∨ ¬ v 33 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b66 : v 66 := u3x0 (d4119 v h) b8 b63
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u3x0 (d4137 v h) b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b34 : ¬ v 34 := u5x0 (d4140 v h) b47 (neg2 b33) b8 b63
  have b31 : v 31 := u5x0 (d3350 v h) b34 (neg2 b88) b69 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b45 : v 45 := u3x0 (d4131 v h) b8 b63
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b43 : ¬ v 43 := u4x2 h.g2.c422 (neg2 b22) (neg2 b24) (neg2 b45)
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b38 : v 38 := u5x0 (d4126 v h) b41 (neg2 b88) b72 b63
  have b40 : ¬ v 40 := u4x3 h.g2.c475 (neg2 b31) (neg2 b33) (neg2 b38)
  have b39 : ¬ v 39 := u4x1 h.g3.c537 (neg2 b38) (neg2 b45) (neg2 b46)
  exact u5x5 (d4123 v h) b39 b40 b41 b72 (neg2 b91)

theorem d4142 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 36 ∨ ¬ v 49 ∨ ¬ v 76 ∨ ¬ v 88 ∨ v 72 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b42 : v 42 := u4x3 h.g5.c1041 b36 b40 b60
  have b74 : ¬ v 74 := u4x3 h.g5.c1040 b36 b40 b60
  have b73 : ¬ v 73 := u5x1 (d1566 v h) (neg2 b88) (neg2 b76) (neg2 b42) (neg2 b49)
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d4143 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 40 ∨ ¬ v 41 ∨ v 79 ∨ ¬ v 12 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b50 : ¬ v 50 := u3x2 (d1835 v h) (neg2 b55) (neg2 b12)
  have b54 : ¬ v 54 := u4x2 h.g3.c565 (neg2 b40) (neg2 b41) (neg2 b55)
  exact u4x4 (d1672 v h) b50 b54 b79 b60

theorem d4144 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 33 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b45 : v 45 := u3x0 (d4131 v h) b8 b63
  have b66 : v 66 := u3x0 (d4119 v h) b8 b63
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u3x0 (d4137 v h) b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b44 : ¬ v 44 := u4x2 h.g2.c427 (neg2 b23) (neg2 b24) (neg2 b45)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b43 : ¬ v 43 := u4x2 h.g2.c422 (neg2 b22) (neg2 b24) (neg2 b45)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  have b49 : v 49 := u4x3 h.g6.c1149 b43 b47 b60
  have b12 : v 12 := u7x3 (d2778 v h) b47 b44 b43 (neg2 b88) b60 (neg2 b91)
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b79 : ¬ v 79 := u5x0 (d2182 v h) (neg2 b45) (neg2 b88) (neg2 b91) (neg2 b46)
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b34 : ¬ v 34 := u5x0 (d4140 v h) b47 (neg2 b33) b8 b63
  have b31 : v 31 := u5x0 (d3350 v h) b34 (neg2 b88) b69 b63
  have b41 : v 41 := u5x0 (d4141 v h) b47 (neg2 b33) b8 b63
  have b36 : ¬ v 36 := u3x2 (d1823 v h) (neg2 b41) (neg2 b12)
  have b40 : v 40 := u6x0 (d4142 v h) b36 (neg2 b49) (neg2 b76) (neg2 b88) b72
  have b55 : ¬ v 55 := u5x0 (d4143 v h) (neg2 b40) (neg2 b41) b79 (neg2 b12)
  have b52 : v 52 := u5x0 (d1990 v h) (neg2 b88) b55 b63 b78
  have b54 : ¬ v 54 := u4x3 h.g2.c517 (neg2 b31) (neg2 b33) (neg2 b52)
  have b50 : ¬ v 50 := u4x2 h.g2.c443 (neg2 b22) (neg2 b24) (neg2 b52)
  exact u4x4 h.g6.c1256 b50 b54 b60 (neg2 b80)

theorem d4145 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 33 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b66 : v 66 := u3x0 (d4119 v h) b8 b63
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u3x0 (d4137 v h) b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b45 : v 45 := u3x0 (d4131 v h) b8 b63
  have b47 : v 47 := u4x0 (d4144 v h) (neg2 b33) b8 b63
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b34 : v 34 := u5x1 (d3350 v h) b31 (neg2 b88) b69 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b50 : ¬ v 50 := u3x1 (d2269 v h) (neg2 b66) (neg2 b51)
  have b52 : ¬ v 52 := u4x3 h.g2.c448 (neg2 b23) (neg2 b24) (neg2 b51)
  exact u6x6 (d4012 v h) b50 b52 (neg2 b88) (neg2 b34) (neg2 b33) b63

theorem d4146 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 33 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b66 : v 66 := u3x0 (d4119 v h) b8 b63
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b47 : v 47 := u4x0 (d4144 v h) (neg2 b33) b8 b63
  have b45 : v 45 := u3x0 (d4131 v h) b8 b63
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u3x0 (d4137 v h) b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b34 : v 34 := u5x1 (d3350 v h) b31 (neg2 b88) b69 b63
  have b54 : ¬ v 54 := u8x0 (d3197 v h) (neg2 b34) (neg2 b47) (neg2 b45) (neg2 b88) b78 (neg2 b33) b63
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b51 : ¬ v 51 := u4x0 (d4145 v h) (neg2 b33) b8 b63
  have b80 : ¬ v 80 := u4x3 h.g6.c1283 b51 b54 b59
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b53 : v 53 := u3x2 h.g8.c1436 (neg2 b91) (neg2 b79)
  have b61 : v 61 := u4x3 h.g6.c1282 b51 b54 b59
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b52 : v 52 := u6x0 (d4138 v h) (neg2 b34) (neg2 b12) (neg2 b33) b8 b63
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b38 : v 38 := u5x0 (d4126 v h) b41 (neg2 b88) b72 b63
  have b40 : ¬ v 40 := u4x1 h.g3.c538 (neg2 b38) (neg2 b45) (neg2 b47)
  have b39 : ¬ v 39 := u4x1 h.g3.c558 (neg2 b38) (neg2 b52) (neg2 b53)
  exact u5x5 (d4123 v h) b39 b40 b41 b72 (neg2 b91)

theorem d4147 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u3x0 (d4137 v h) b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b45 : v 45 := u3x0 (d4131 v h) b8 b63
  have b66 : v 66 := u3x0 (d4119 v h) b8 b63
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b47 : v 47 := u4x0 (d4144 v h) (neg2 b33) b8 b63
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b34 : v 34 := u5x1 (d3350 v h) b31 (neg2 b88) b69 b63
  have b54 : ¬ v 54 := u8x0 (d3197 v h) (neg2 b34) (neg2 b47) (neg2 b45) (neg2 b88) b78 (neg2 b33) b63
  have b51 : ¬ v 51 := u4x0 (d4145 v h) (neg2 b33) b8 b63
  have b61 : v 61 := u4x3 h.g6.c1282 b51 b54 b59
  have b56 : v 56 := u4x3 h.g7.c1284 b51 b54 b59
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b52 : v 52 := u6x0 (d4138 v h) (neg2 b34) (neg2 b12) (neg2 b33) b8 b63
  have b41 : v 41 := u4x0 (d4146 v h) (neg2 b33) b8 b63
  have b40 : ¬ v 40 := u4x2 h.g2.c481 (neg2 b33) (neg2 b34) (neg2 b41)
  have b36 : ¬ v 36 := u3x2 (d1823 v h) (neg2 b41) (neg2 b12)
  have b42 : v 42 := u4x3 h.g5.c1041 b36 b40 b60
  have b74 : ¬ v 74 := u4x3 h.g5.c1040 b36 b40 b60
  have b38 : ¬ v 38 := u4x0 h.g3.c561 (neg2 b42) (neg2 b52) (neg2 b56)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  exact u3x3 h.g7.c1409 (neg2 b88) (neg2 b73) b38

theorem d4148 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b45 : v 45 := u3x0 (d4131 v h) b8 b63
  have b66 : v 66 := u3x0 (d4119 v h) b8 b63
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u3x0 (d4137 v h) b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b43 : ¬ v 43 := u4x2 h.g2.c422 (neg2 b22) (neg2 b24) (neg2 b45)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b33 : ¬ v 33 := u3x0 (d4147 v h) b8 b63
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b47 : v 47 := u5x1 (d4132 v h) b43 (neg2 b32) (neg2 b35) (neg2 b91)
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b38 : v 38 := u5x0 (d4126 v h) b41 (neg2 b88) b72 b63
  have b40 : ¬ v 40 := u4x1 h.g3.c538 (neg2 b38) (neg2 b45) (neg2 b47)
  have b39 : ¬ v 39 := u4x3 h.g2.c474 (neg2 b31) (neg2 b32) (neg2 b38)
  exact u5x5 (d4123 v h) b39 b40 b41 b72 (neg2 b91)

theorem d4149 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 36 ∨ ¬ v 32 ∨ ¬ v 35 ∨ v 72 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b42 : v 42 := u4x3 h.g5.c1041 b36 b40 b60
  have b74 : ¬ v 74 := u4x3 h.g5.c1040 b36 b40 b60
  have b39 : ¬ v 39 := u4x2 h.g2.c480 (neg2 b32) (neg2 b35) (neg2 b42)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  exact u3x3 h.g8.c1434 (neg2 b91) (neg2 b73) b39

theorem d4150 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr z)
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b59 : ¬ v 59 := u3x1 (d3479 v h) b8 b92
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b66 : v 66 := u3x0 (d4119 v h) b8 b63
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b45 : v 45 := u3x0 (d4131 v h) b8 b63
  have b89 : ¬ v 89 := u3x0 (d4137 v h) b8 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b43 : ¬ v 43 := u4x2 h.g2.c422 (neg2 b22) (neg2 b24) (neg2 b45)
  have b33 : ¬ v 33 := u3x0 (d4147 v h) b8 b63
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b79 : ¬ v 79 := u5x0 (d2046 v h) (neg2 b91) (neg2 b32) (neg2 b88) (neg2 b31)
  have b47 : v 47 := u5x1 (d4132 v h) b43 (neg2 b32) (neg2 b35) (neg2 b91)
  have b49 : ¬ v 49 := u4x2 (d4089 v h) (neg2 b31) (neg2 b45) b33
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b26 : ¬ v 26 := u4x1 h.g2.c433 (neg2 b24) (neg2 b45) (neg2 b47)
  have b12 : v 12 := u7x0 (d4116 v h) b26 (neg2 b45) b49 (neg2 b88) b33 b8
  have b41 : v 41 := u3x0 (d4148 v h) b8 b63
  have b36 : ¬ v 36 := u3x2 (d1823 v h) (neg2 b41) (neg2 b12)
  have b40 : v 40 := u6x0 (d4149 v h) b36 (neg2 b32) (neg2 b35) b72 (neg2 b91)
  have b55 : ¬ v 55 := u5x0 (d4143 v h) (neg2 b40) (neg2 b41) b79 (neg2 b12)
  have b52 : v 52 := u5x0 (d1990 v h) (neg2 b88) b55 b63 b78
  have b51 : ¬ v 51 := u4x2 h.g2.c448 (neg2 b23) (neg2 b24) (neg2 b52)
  have b54 : ¬ v 54 := u4x3 h.g3.c580 (neg2 b45) (neg2 b47) (neg2 b52)
  exact u4x4 h.g6.c1283 b51 b54 b59 (neg2 b80)

theorem d4151 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 47 ∨ v 77 ∨ ¬ v 89 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b66 : v 66 := u2x1 h.g7.c1421 (neg2 b90)
  have b7 : v 7 := u2x1 (d1887 v h) (neg2 b90)
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b68 : ¬ v 68 := u4x3 (d3811 v h) (neg2 b89) (neg2 b66) b47
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b46 : v 46 := u4x0 h.g6.c1231 b47 (neg2 b76) b68
  have b43 : ¬ v 43 := u3x0 (d1827 v h) (neg2 b46) (neg2 b8)
  have b44 : ¬ v 44 := u3x0 (d1791 v h) (neg2 b7) (neg2 b46)
  have b62 : v 62 := u4x3 h.g6.c1147 b43 b47 b60
  have b61 : v 61 := u4x3 h.g6.c1177 b44 b47 (neg2 b76)
  exact u5x5 (d3944 v h) (neg2 b89) (neg2 b61) (neg2 b7) (neg2 b62) (neg2 b8)

theorem d4152 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 52 ∨ v 31 ∨ ¬ v 91 ∨ v 47 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  have b49 : v 49 := u4x3 h.g6.c1149 b43 b47 b60
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b69 : v 69 := u7x5 (d3402 v h) b31 (neg2 b46) (neg2 b89) (neg2 b91) (neg2 b49) b63
  have b78 : v 78 := u7x6 (d2089 v h) b52 b63 (neg2 b49) (neg2 b46) (neg2 b91) (neg2 b89)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  exact u3x3 (d1732 v h) (neg2 b78) (neg2 b30) (neg2 b29)

theorem d4153 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 31 ∨ v 47 ∨ v 77 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b90 : ¬ v 90 := u5x0 (d4151 v h) b47 b77 (neg2 b89) (neg2 b8)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b43 : v 43 := u7x0 (d4152 v h) b52 b31 (neg2 b91) b47 (neg2 b89) b63
  have b46 : ¬ v 46 := u3x1 (d1827 v h) (neg2 b43) (neg2 b8)
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b75 : v 75 := u3x0 h.g8.c1447 b76 b77
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b32 : ¬ v 32 := u7x2 (d2872 v h) b52 b78 (neg2 b35) (neg2 b91) (neg2 b89) b63
  exact u3x3 h.g8.c1433 (neg2 b91) (neg2 b70) b32

theorem d4154 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 12 ∨ v 66 ∨ ¬ v 52 ∨ ¬ v 91 ∨ v 47 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  have b49 : v 49 := u4x3 h.g6.c1149 b43 b47 b60
  have b62 : v 62 := u4x3 h.g6.c1147 b43 b47 b60
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  have b14 : ¬ v 14 := u4x1 h.g1.c249 (neg2 b8) (neg2 b46) (neg2 b49)
  have b7 : ¬ v 7 := u7x4 (d3176 v h) (neg2 b46) (neg2 b65) (neg2 b49) (neg2 b5) (neg2 b91) (neg2 b8)
  have b51 : ¬ v 51 := u3x2 (d1796 v h) (neg2 b5) (neg2 b52)
  have b6 : v 6 := u4x0 h.g4.c705 b63 b12 b14
  have b11 : v 11 := u3x2 (d1853 v h) (neg2 b62) b7
  have b78 : ¬ v 78 := u2x0 (d1884 v h) b51
  have b53 : ¬ v 53 := u4x3 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b52)
  have b55 : ¬ v 55 := u4x3 h.g0.c140 (neg2 b5) (neg2 b11) (neg2 b52)
  have b79 : ¬ v 79 := u3x1 h.g8.c1436 (neg2 b91) b53
  have b80 : ¬ v 80 := u4x3 h.g7.c1325 b53 b66 b55
  exact u3x3 h.g8.c1448 b78 b79 b80

theorem d4155 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 66 ∨ v 31 ∨ v 47 ∨ ¬ v 33 ∨ v 45 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b52 : v 52 := u6x0 (d4153 v h) b31 b47 b77 (neg2 b89) b63
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b90 : ¬ v 90 := u5x0 (d4151 v h) b47 b77 (neg2 b89) (neg2 b8)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b43 : v 43 := u8x0 (d4154 v h) b12 b66 (neg2 b52) (neg2 b91) b47 (neg2 b89) b63
  have b46 : ¬ v 46 := u3x1 (d1827 v h) (neg2 b43) (neg2 b8)
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b75 : v 75 := u3x0 h.g8.c1447 b76 b77
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b14 : ¬ v 14 := u4x1 h.g0.c207 (neg2 b8) (neg2 b32) (neg2 b35)
  have b64 : ¬ v 64 := u7x0 (d4056 v h) (neg2 b44) (neg2 b43) (neg2 b32) (neg2 b65) (neg2 b33) (neg2 b91)
  have b49 : v 49 := u8x4 (d4058 v h) b45 (neg2 b43) (neg2 b32) (neg2 b89) (neg2 b33) (neg2 b91) b63
  have b6 : v 6 := u4x0 h.g4.c705 b63 b12 b14
  have b13 : ¬ v 13 := u3x1 (d1794 v h) (neg2 b44) (neg2 b49)
  have b11 : v 11 := u4x3 (d2561 v h) b13 (neg2 b6) (neg2 b8)
  have b53 : ¬ v 53 := u4x3 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b52)
  have b5 : v 5 := u3x1 (d1839 v h) b13 b64
  have b55 : ¬ v 55 := u4x3 h.g0.c140 (neg2 b5) (neg2 b11) (neg2 b52)
  have b79 : ¬ v 79 := u3x1 h.g8.c1436 (neg2 b91) b53
  have b80 : ¬ v 80 := u4x3 h.g7.c1325 b53 b66 b55
  exact u3x3 h.g8.c1448 b78 b79 b80

theorem d4156 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 12 ∨ v 31 ∨ ¬ v 91 ∨ v 47 ∨ ¬ v 33 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  have b49 : v 49 := u4x3 h.g6.c1149 b43 b47 b60
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b29 : ¬ v 29 := u6x2 (d3978 v h) (neg2 b12) (neg2 b49) (neg2 b33) (neg2 b91) b63
  have b69 : v 69 := u7x5 (d3402 v h) b31 (neg2 b46) (neg2 b89) (neg2 b91) (neg2 b49) b63
  exact u2x2 (d1875 v h) (neg2 b69) b29

theorem d4157 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 31 ∨ v 47 ∨ ¬ v 33 ∨ v 45 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b90 : ¬ v 90 := u5x0 (d4151 v h) b47 b77 (neg2 b89) (neg2 b8)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b12 : v 12 := u8x0 (d4155 v h) b66 b31 b47 (neg2 b33) b45 (neg2 b89) b63
  have b43 : v 43 := u8x0 (d4156 v h) (neg2 b12) b31 (neg2 b91) b47 (neg2 b33) (neg2 b89) b63
  have b46 : ¬ v 46 := u3x1 (d1827 v h) (neg2 b43) (neg2 b8)
  have b48 : ¬ v 48 := u3x0 (d1829 v h) (neg2 b43) (neg2 b12)
  have b49 : v 49 := u4x3 h.g6.c1218 b46 b66 b48
  have b75 : v 75 := u5x2 (d2163 v h) b46 (neg2 b91) b48 b66
  have b70 : v 70 := u8x1 (d3175 v h) b46 (neg2 b89) (neg2 b91) b66 (neg2 b33) b63 b48
  have b68 : v 68 := u4x3 h.g6.c1234 b46 b47 b48
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  have b13 : ¬ v 13 := u3x1 (d1794 v h) (neg2 b44) (neg2 b49)
  have b64 : ¬ v 64 := u7x0 (d4056 v h) (neg2 b44) (neg2 b43) (neg2 b32) (neg2 b65) (neg2 b33) (neg2 b91)
  exact u12x12 (d2476 v h) (neg2 b8) b63 (neg2 b26) (neg2 b24) (neg2 b89) b13 b78 (neg2 b43) (neg2 b49) b66 b64 (neg2 b91)

theorem d4158 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 47 ∨ ¬ v 33 ∨ v 45 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b90 : ¬ v 90 := u5x0 (d4151 v h) b47 b77 (neg2 b89) (neg2 b8)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b66 : v 66 := u7x0 (d4157 v h) b31 b47 (neg2 b33) b45 (neg2 b89) b63
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b49 : v 49 := u5x2 (d2007 v h) b45 b75 (neg2 b89) b63
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b46 : ¬ v 46 := u7x1 (d3402 v h) b31 (neg2 b89) (neg2 b91) (neg2 b49) b69 b63
  exact u3x3 h.g8.c1435 (neg2 b91) (neg2 b76) b46

theorem d4159 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 34 ∨ v 66 ∨ v 69 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b71 : ¬ v 71 := u4x3 h.g5.c1001 b32 b66 b34
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d4160 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 66 ∨ ¬ v 31 ∨ ¬ v 91 ∨ v 47 ∨ ¬ v 33 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  have b49 : v 49 := u4x3 h.g6.c1149 b43 b47 b60
  have b62 : v 62 := u4x3 h.g6.c1147 b43 b47 b60
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  have b14 : ¬ v 14 := u4x1 h.g1.c249 (neg2 b8) (neg2 b46) (neg2 b49)
  have b50 : v 50 := u8x0 (d4024 v h) (neg2 b89) (neg2 b46) (neg2 b31) (neg2 b49) (neg2 b33) (neg2 b91) b63
  have b7 : ¬ v 7 := u7x4 (d3176 v h) (neg2 b46) (neg2 b65) (neg2 b49) (neg2 b5) (neg2 b91) (neg2 b8)
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b11 : v 11 := u3x2 (d1853 v h) (neg2 b62) b7
  have b34 : ¬ v 34 := u4x3 h.g0.c77 (neg2 b5) (neg2 b11) (neg2 b31)
  have b32 : v 32 := u5x0 (d4159 v h) b34 b66 b69 (neg2 b91)
  have b6 : ¬ v 6 := u4x0 h.g0.c201 (neg2 b8) (neg2 b31) (neg2 b32)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b24 : ¬ v 24 := u6x0 (d3210 v h) (neg2 b31) (neg2 b33) (neg2 b67) b61 (neg2 b5)
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  exact u4x4 h.g7.c1324 b53 b66 b55 b68

theorem d4161 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 44 ∨ ¬ v 48 ∨ ¬ v 43 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b11 : ¬ v 11 := u3x1 (d1793 v h) (neg2 b44) (neg2 b48)
  have b6 : v 6 := u4x2 (d3267 v h) (neg2 b43) (neg2 b49) (neg2 b48)
  have b13 : ¬ v 13 := u3x1 (d1794 v h) (neg2 b44) (neg2 b49)
  exact u4x4 (d2561 v h) b13 (neg2 b6) (neg2 b8) b11

theorem d4162 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 11 ∨ ¬ v 18 ∨ v 78 ∨ v 12 ∨ v 90 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b80 : ¬ v 80 := u3x1 h.g7.c1419 (neg2 b89) b52
  have b56 : v 56 := u5x1 (d2004 v h) b52 (neg2 b89) b63 b78
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b53 : v 53 := u3x2 h.g8.c1436 (neg2 b91) (neg2 b79)
  have b62 : v 62 := u7x1 (d2462 v h) (neg2 b18) (neg2 b53) (neg2 b91) (neg2 b65) b90 (neg2 b8)
  have b14 : ¬ v 14 := u4x1 h.g1.c270 (neg2 b8) (neg2 b53) (neg2 b56)
  have b6 : ¬ v 6 := u4x3 (d1740 v h) (neg2 b62) b11 (neg2 b8)
  exact u4x4 h.g4.c705 b6 b63 b12 b14

theorem d4163 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 31 ∨ v 47 ∨ ¬ v 33 ∨ v 77 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b90 : ¬ v 90 := u5x0 (d4151 v h) b47 b77 (neg2 b89) (neg2 b8)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b43 : v 43 := u8x0 (d4160 v h) b66 (neg2 b31) (neg2 b91) b47 (neg2 b33) (neg2 b89) b63
  have b46 : ¬ v 46 := u3x1 (d1827 v h) (neg2 b43) (neg2 b8)
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b48 : v 48 := u7x6 (d2884 v h) b46 b66 (neg2 b33) (neg2 b91) (neg2 b31) b63
  have b75 : v 75 := u3x0 h.g8.c1447 b76 b77
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b64 : v 64 := u3x0 (d2560 v h) (neg2 b48) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b11 : ¬ v 11 := u3x1 (d1793 v h) (neg2 b44) (neg2 b48)
  have b32 : ¬ v 32 := u7x3 (d4056 v h) (neg2 b64) (neg2 b44) (neg2 b43) (neg2 b65) (neg2 b33) (neg2 b91)
  have b34 : v 34 := u5x1 (d4159 v h) b32 b66 b69 (neg2 b91)
  have b52 : v 52 := u8x0 (d4162 v h) b11 (neg2 b18) b78 b12 b90 (neg2 b89) b63
  have b54 : ¬ v 54 := u4x3 h.g2.c517 (neg2 b31) (neg2 b33) (neg2 b52)
  have b55 : ¬ v 55 := u4x3 h.g2.c518 (neg2 b31) (neg2 b34) (neg2 b52)
  have b51 : ¬ v 51 := u7x0 (d2233 v h) (neg2 b43) b60 (neg2 b52) b54 b11 (neg2 b44)
  have b80 : ¬ v 80 := u4x3 h.g7.c1289 b51 b54 b55
  have b61 : v 61 := u4x3 h.g7.c1288 b51 b54 b55
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b6 : v 6 := u3x2 (d1862 v h) (neg2 b61) b12
  have b53 : v 53 := u3x2 h.g8.c1436 (neg2 b91) (neg2 b79)
  exact u4x4 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b52) (neg2 b53)

theorem d4164 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 33 ∨ v 45 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b90 : ¬ v 90 := u5x0 (d4151 v h) b47 b77 (neg2 b89) (neg2 b8)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b31 : v 31 := u6x0 (d4158 v h) b47 (neg2 b33) b45 (neg2 b89) b63
  have b66 : v 66 := u7x0 (d4163 v h) (neg2 b31) b47 (neg2 b33) b77 (neg2 b89) b63
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b49 : v 49 := u5x2 (d2007 v h) b45 b75 (neg2 b89) b63
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b14 : ¬ v 14 := u4x1 h.g1.c249 (neg2 b8) (neg2 b46) (neg2 b49)
  have b50 : v 50 := u8x0 (d4024 v h) (neg2 b89) (neg2 b46) (neg2 b31) (neg2 b49) (neg2 b33) (neg2 b91) b63
  have b52 : v 52 := u7x0 (d2089 v h) b63 (neg2 b49) (neg2 b46) (neg2 b91) (neg2 b89) b78
  have b6 : ¬ v 6 := u3x1 (d1832 v h) (neg2 b52) (neg2 b50)
  have b24 : ¬ v 24 := u4x1 h.g2.c443 (neg2 b22) (neg2 b50) (neg2 b52)
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  exact u6x6 (d2014 v h) b47 b59 b61 (neg2 b89) b24 (neg2 b66)

theorem d4165 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 52 ∨ v 12 ∨ v 54 ∨ ¬ v 7 ∨ ¬ v 66 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b5 : ¬ v 5 := u8x1 (d3184 v h) b54 (neg2 b7) b6 (neg2 b89) (neg2 b66) b63 (neg2 b8)
  have b14 : v 14 := u3x0 (d1863 v h) b12 b6
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  exact u7x7 (d2996 v h) b52 b54 b78 (neg2 b14) (neg2 b89) b63 b62

theorem d4166 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 12 ∨ ¬ v 49 ∨ ¬ v 7 ∨ ¬ v 66 ∨ ¬ v 47 ∨ ¬ v 33 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b54 : ¬ v 54 := u8x1 (d3185 v h) (neg2 b49) (neg2 b47) (neg2 b89) b69 b78 (neg2 b33) b63
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b80 : ¬ v 80 := u3x1 h.g7.c1419 (neg2 b89) b52
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b6 : v 6 := u8x0 (d4165 v h) b52 b12 b54 (neg2 b7) (neg2 b66) (neg2 b89) b63
  have b24 : ¬ v 24 := u3x1 (d1808 v h) (neg2 b22) (neg2 b6)
  have b5 : ¬ v 5 := u4x0 h.g0.c12 (neg2 b7) (neg2 b6) (neg2 b8)
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b53 : v 53 := u4x0 h.g7.c1339 b54 (neg2 b79) b68
  have b50 : v 50 := u8x0 (d4017 v h) (neg2 b47) b62 (neg2 b89) (neg2 b49) b69 (neg2 b33) b63
  exact u3x3 (d1833 v h) (neg2 b8) (neg2 b53) (neg2 b50)

theorem d4167 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 12 ∨ ¬ v 49 ∨ ¬ v 7 ∨ ¬ v 66 ∨ ¬ v 47 ∨ ¬ v 33 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b52 : v 52 := u9x0 (d4166 v h) b12 (neg2 b49) (neg2 b7) (neg2 b66) (neg2 b47) (neg2 b33) (neg2 b89) b63
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b54 : ¬ v 54 := u8x1 (d3185 v h) (neg2 b49) (neg2 b47) (neg2 b89) b69 b78 (neg2 b33) b63
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b5 : ¬ v 5 := u8x1 (d3184 v h) b54 (neg2 b7) b6 (neg2 b89) (neg2 b66) b63 (neg2 b8)
  have b14 : v 14 := u3x0 (d1863 v h) b12 b6
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b28 : ¬ v 28 := u3x0 (d1812 v h) (neg2 b14) (neg2 b22)
  have b50 : v 50 := u8x0 (d4017 v h) (neg2 b47) b62 (neg2 b89) (neg2 b49) b69 (neg2 b33) b63
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b56 : ¬ v 56 := u3x0 (d1836 v h) (neg2 b14) (neg2 b50)
  have b24 : ¬ v 24 := u4x1 h.g2.c443 (neg2 b22) (neg2 b50) (neg2 b52)
  have b67 : v 67 := u4x2 h.g7.c1338 b53 b54 b56
  exact u4x4 h.g5.c900 b24 (neg2 b66) (neg2 b67) b28

theorem d4168 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 49 ∨ ¬ v 7 ∨ ¬ v 66 ∨ ¬ v 47 ∨ ¬ v 33 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b54 : ¬ v 54 := u8x1 (d3185 v h) (neg2 b49) (neg2 b47) (neg2 b89) b69 b78 (neg2 b33) b63
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b52 : v 52 := u9x0 (d4166 v h) b12 (neg2 b49) (neg2 b7) (neg2 b66) (neg2 b47) (neg2 b33) (neg2 b89) b63
  have b6 : v 6 := u9x0 (d4167 v h) b12 (neg2 b49) (neg2 b7) (neg2 b66) (neg2 b47) (neg2 b33) (neg2 b89) b63
  have b50 : ¬ v 50 := u3x2 (d1832 v h) (neg2 b52) (neg2 b6)
  have b5 : ¬ v 5 := u4x0 h.g0.c12 (neg2 b7) (neg2 b6) (neg2 b8)
  have b62 : v 62 := u4x3 h.g6.c1255 b50 b54 b60
  exact u3x3 h.g7.c1413 (neg2 b89) (neg2 b62) b5

theorem d4170 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 11 ∨ v 27 ∨ ¬ v 66 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x1 (d1808 v h) (neg2 b22) (neg2 b6)
  have b13 : v 13 := u4x0 (d2561 v h) (neg2 b6) (neg2 b8) b11
  have b28 : v 28 := u4x3 h.g5.c903 b24 (neg2 b66) b27
  exact u3x3 (d1776 v h) (neg2 b28) (neg2 b13) (neg2 b23)

theorem d4171 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 33 ∨ v 45 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b47 : v 47 := u5x0 (d4164 v h) (neg2 b33) b45 (neg2 b89) b63
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b66 : v 66 := u2x1 h.g7.c1421 (neg2 b90)
  have b7 : v 7 := u2x1 (d1887 v h) (neg2 b90)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b49 : v 49 := u5x2 (d2007 v h) b45 b75 (neg2 b89) b63
  have b54 : ¬ v 54 := u8x1 (d3185 v h) (neg2 b49) (neg2 b47) (neg2 b89) b69 b78 (neg2 b33) b63
  have b12 : v 12 := u8x0 (d4168 v h) (neg2 b49) (neg2 b7) (neg2 b66) (neg2 b47) (neg2 b33) (neg2 b89) b63
  have b27 : ¬ v 27 := u3x0 (d1811 v h) (neg2 b22) (neg2 b12)
  have b11 : ¬ v 11 := u4x1 h.g0.c17 (neg2 b7) (neg2 b8) (neg2 b12)
  have b6 : ¬ v 6 := u5x0 (d4170 v h) b11 b27 (neg2 b66) (neg2 b8)
  have b5 : ¬ v 5 := u8x1 (d3184 v h) b54 (neg2 b7) b6 (neg2 b89) (neg2 b66) b63 (neg2 b8)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b13 : v 13 := u3x2 (d1845 v h) b5 b11
  have b59 : v 59 := u6x1 (d1456 v h) b54 b60 b61 b62 (neg2 b66)
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8)
  exact u4x4 h.g3.c702 b6 b63 (neg2 b59) b14

theorem d4172 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 35 ∨ ¬ v 91 ∨ ¬ v 47 ∨ ¬ v 33 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b69 : v 69 := u5x3 (d1998 v h) b31 (neg2 b89) b35 b63
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b75 : ¬ v 75 := u2x1 (d2864 v h) (neg2 b69)
  have b48 : ¬ v 48 := u4x3 h.g2.c502 (neg2 b33) (neg2 b34) (neg2 b47)
  exact u7x7 (d2135 v h) (neg2 b91) (neg2 b8) b75 b48 (neg2 b47) (neg2 b89) (neg2 b29)

theorem d4173 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 31 ∨ ¬ v 49 ∨ ¬ v 91 ∨ ¬ v 33 ∨ ¬ v 89 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b43 : ¬ v 43 := u3x0 (d1830 v h) (neg2 b49) (neg2 b14)
  have b46 : ¬ v 46 := u4x2 h.g1.c249 (neg2 b8) (neg2 b14) (neg2 b49)
  have b76 : v 76 := u5x0 (d4034 v h) (neg2 b89) b43 (neg2 b31) (neg2 b33)
  exact u3x3 h.g8.c1435 (neg2 b91) (neg2 b76) b46

theorem d4174 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 64 ∨ ¬ v 34 ∨ ¬ v 6 ∨ ¬ v 31 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u3x1 (d1839 v h) b13 b64
  have b11 : v 11 := u4x3 (d2561 v h) b13 (neg2 b6) (neg2 b8)
  exact u4x4 h.g0.c77 (neg2 b5) (neg2 b11) (neg2 b31) (neg2 b34)

theorem d4175 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 12 ∨ v 66 ∨ ¬ v 91 ∨ ¬ v 47 ∨ ¬ v 33 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b31 : v 31 := u7x0 (d4172 v h) b35 (neg2 b91) (neg2 b47) (neg2 b33) (neg2 b89) b63
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b14 : ¬ v 14 := u7x0 (d4173 v h) (neg2 b31) (neg2 b49) (neg2 b91) (neg2 b33) (neg2 b89) (neg2 b8)
  have b6 : v 6 := u4x0 h.g4.c705 b63 b12 b14
  have b32 : ¬ v 32 := u4x3 h.g0.c201 (neg2 b6) (neg2 b8) (neg2 b31)
  have b48 : ¬ v 48 := u6x5 (d3424 v h) (neg2 b47) (neg2 b49) b32 (neg2 b33) b66
  have b34 : v 34 := u5x1 (d4159 v h) b32 b66 b69 (neg2 b91)
  have b46 : v 46 := u7x0 (d2884 v h) b66 (neg2 b33) (neg2 b91) (neg2 b31) b63 b48
  have b18 : ¬ v 18 := u6x0 (d2836 v h) (neg2 b65) b60 (neg2 b47) (neg2 b46) (neg2 b8)
  have b50 : v 50 := u8x0 (d4024 v h) (neg2 b89) (neg2 b46) (neg2 b31) (neg2 b49) (neg2 b33) (neg2 b91) b63
  have b64 : ¬ v 64 := u4x2 h.g4.c809 b18 b66 (neg2 b65)
  have b13 : v 13 := u6x0 (d4174 v h) b64 (neg2 b34) (neg2 b6) (neg2 b31) (neg2 b8)
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  have b56 : v 56 := u4x3 h.g7.c1293 b52 b63 b64
  have b78 : v 78 := u7x6 (d2089 v h) b52 b63 (neg2 b49) (neg2 b46) (neg2 b91) (neg2 b89)
  have b51 : ¬ v 51 := u3x1 (d1800 v h) (neg2 b13) (neg2 b56)
  exact u2x2 (d1884 v h) (neg2 b78) b51

theorem d4176 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 66 ∨ ¬ v 33 ∨ v 45 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b90 : ¬ v 90 := u5x0 (d4171 v h) (neg2 b33) b45 (neg2 b89) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b47 : v 47 := u5x0 (d4164 v h) (neg2 b33) b45 (neg2 b89) b63
  have b48 : v 48 := u4x2 h.g6.c1191 b45 b63 b49
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b32 : v 32 := u5x0 (d4159 v h) b34 b66 b69 (neg2 b91)
  exact u8x8 (d4058 v h) b45 (neg2 b43) (neg2 b32) (neg2 b89) b49 (neg2 b33) (neg2 b91) b63

theorem d4177 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 31 ∨ ¬ v 12 ∨ v 66 ∨ ¬ v 91 ∨ ¬ v 33 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b48 : v 48 := u7x6 (d2884 v h) b46 b66 (neg2 b33) (neg2 b91) (neg2 b31) b63
  have b43 : v 43 := u5x2 (d4034 v h) b76 (neg2 b89) (neg2 b31) (neg2 b33)
  exact u3x3 (d1829 v h) (neg2 b48) (neg2 b43) (neg2 b12)

theorem d4178 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 33 ∨ v 45 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b90 : ¬ v 90 := u5x0 (d4171 v h) (neg2 b33) b45 (neg2 b89) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b47 : v 47 := u5x0 (d4164 v h) (neg2 b33) b45 (neg2 b89) b63
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b49 : v 49 := u6x0 (d4176 v h) b66 (neg2 b33) b45 (neg2 b89) b63
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b12 : v 12 := u8x1 (d4175 v h) (neg2 b49) b66 (neg2 b91) (neg2 b47) (neg2 b33) (neg2 b89) b63
  have b31 : v 31 := u7x0 (d4172 v h) b35 (neg2 b91) (neg2 b47) (neg2 b33) (neg2 b89) b63
  have b14 : ¬ v 14 := u7x0 (d4173 v h) (neg2 b31) (neg2 b49) (neg2 b91) (neg2 b33) (neg2 b89) (neg2 b8)
  have b46 : v 46 := u8x0 (d4177 v h) (neg2 b31) (neg2 b12) b66 (neg2 b91) (neg2 b33) (neg2 b89) b63
  have b18 : ¬ v 18 := u6x0 (d2836 v h) (neg2 b65) b60 (neg2 b47) (neg2 b46) (neg2 b8)
  have b34 : v 34 := u6x1 (d4027 v h) (neg2 b47) (neg2 b46) (neg2 b49) (neg2 b33) b66
  have b64 : ¬ v 64 := u4x2 h.g4.c809 b18 b66 (neg2 b65)
  have b6 : ¬ v 6 := u4x0 h.g0.c203 (neg2 b12) (neg2 b31) (neg2 b34)
  exact u3x3 (d1857 v h) b14 b64 b6

theorem d4179 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 45 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b47 : v 47 := u5x0 (d4164 v h) (neg2 b33) b45 (neg2 b89) b63
  have b90 : ¬ v 90 := u5x0 (d4171 v h) (neg2 b33) b45 (neg2 b89) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b66 : v 66 := u5x0 (d4178 v h) (neg2 b33) b45 (neg2 b89) b63
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b49 : v 49 := u5x2 (d2007 v h) b45 b75 (neg2 b89) b63
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b31 : v 31 := u7x0 (d4172 v h) b35 (neg2 b91) (neg2 b47) (neg2 b33) (neg2 b89) b63
  have b14 : ¬ v 14 := u4x1 h.g1.c249 (neg2 b8) (neg2 b46) (neg2 b49)
  have b18 : ¬ v 18 := u6x0 (d2836 v h) (neg2 b65) b60 (neg2 b47) (neg2 b46) (neg2 b8)
  have b50 : v 50 := u8x0 (d4024 v h) (neg2 b89) (neg2 b46) (neg2 b31) (neg2 b49) (neg2 b33) (neg2 b91) b63
  have b52 : v 52 := u7x0 (d2089 v h) b63 (neg2 b49) (neg2 b46) (neg2 b91) (neg2 b89) b78
  have b64 : ¬ v 64 := u4x2 (d1911 v h) b18 b90 (neg2 b65)
  have b6 : ¬ v 6 := u3x1 (d1832 v h) (neg2 b52) (neg2 b50)
  exact u3x3 (d1857 v h) b14 b64 b6

theorem d4180 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 12 ∨ ¬ v 49 ∨ v 66 ∨ v 47 ∨ v 45 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b90 : ¬ v 90 := u5x0 (d4151 v h) b47 b77 (neg2 b89) (neg2 b8)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b33 : ¬ v 33 := u4x0 (d4179 v h) b45 (neg2 b89) b63
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b52 : v 52 := u6x0 (d4153 v h) b31 b47 b77 (neg2 b89) b63
  have b43 : v 43 := u8x0 (d4154 v h) b12 b66 (neg2 b52) (neg2 b91) b47 (neg2 b89) b63
  have b46 : ¬ v 46 := u3x1 (d1827 v h) (neg2 b43) (neg2 b8)
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b6 : v 6 := u4x0 h.g4.c705 b63 b12 b14
  have b75 : v 75 := u3x0 h.g8.c1447 b76 b77
  have b53 : ¬ v 53 := u4x3 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b52)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b79 : ¬ v 79 := u3x1 h.g8.c1436 (neg2 b91) b53
  have b13 : ¬ v 13 := u3x1 (d1794 v h) (neg2 b44) (neg2 b49)
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b11 : v 11 := u4x3 (d2561 v h) b13 (neg2 b6) (neg2 b8)
  have b29 : ¬ v 29 := u4x0 h.g2.c489 (neg2 b35) (neg2 b43) (neg2 b49)
  have b62 : v 62 := u4x3 h.g5.c934 b29 b33 (neg2 b70)
  have b55 : v 55 := u4x2 h.g7.c1325 b53 b66 (neg2 b80)
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  exact u4x4 h.g0.c140 (neg2 b5) (neg2 b11) (neg2 b52) (neg2 b55)

theorem d4181 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 49 ∨ v 66 ∨ v 47 ∨ v 45 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b90 : ¬ v 90 := u5x0 (d4151 v h) b47 b77 (neg2 b89) (neg2 b8)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b33 : ¬ v 33 := u4x0 (d4179 v h) b45 (neg2 b89) b63
  have b31 : v 31 := u8x0 (d4180 v h) b12 (neg2 b49) b66 b47 b45 (neg2 b89) b63
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b14 : ¬ v 14 := u4x1 h.g0.c207 (neg2 b8) (neg2 b32) (neg2 b35)
  have b6 : ¬ v 6 := u4x0 h.g0.c201 (neg2 b8) (neg2 b31) (neg2 b32)
  exact u4x4 h.g4.c705 b6 b63 b12 b14

theorem d4182 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ v 31 ∨ ¬ v 12 ∨ ¬ v 49 ∨ ¬ v 91 ∨ v 45 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b33 : ¬ v 33 := u4x0 (d4179 v h) b45 (neg2 b89) b63
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b29 : ¬ v 29 := u5x1 (d2215 v h) (neg2 b12) (neg2 b30) (neg2 b91) b60
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b46 : ¬ v 46 := u7x1 (d3402 v h) b31 (neg2 b89) (neg2 b91) (neg2 b49) b69 b63
  have b44 : ¬ v 44 := u4x2 h.g2.c494 (neg2 b30) (neg2 b35) (neg2 b49)
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d4183 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 49 ∨ v 66 ∨ v 47 ∨ v 45 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b12 : v 12 := u7x0 (d4181 v h) (neg2 b49) b66 b47 b45 (neg2 b89) b63
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b90 : ¬ v 90 := u5x0 (d4151 v h) b47 b77 (neg2 b89) (neg2 b8)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b33 : ¬ v 33 := u4x0 (d4179 v h) b45 (neg2 b89) b63
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b52 : v 52 := u6x0 (d4153 v h) b31 b47 b77 (neg2 b89) b63
  have b30 : ¬ v 30 := u8x0 (d4182 v h) b31 (neg2 b12) (neg2 b49) (neg2 b91) b45 (neg2 b89) b63
  have b61 : v 61 := u4x2 (d2979 v h) b30 b71 b33
  have b6 : v 6 := u3x2 h.g7.c1414 (neg2 b89) (neg2 b61)
  have b55 : ¬ v 55 := u4x3 h.g1.c266 (neg2 b6) (neg2 b12) (neg2 b52)
  have b53 : ¬ v 53 := u4x3 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b52)
  have b50 : ¬ v 50 := u3x2 (d1832 v h) (neg2 b52) (neg2 b6)
  have b80 : ¬ v 80 := u4x3 h.g7.c1325 b53 b66 b55
  have b79 : ¬ v 79 := u3x1 h.g8.c1436 (neg2 b91) b53
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  exact u3x3 h.g8.c1448 b78 b79 b80

theorem d4184 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 91 ∨ v 33 ∨ ¬ v 89 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b71 : ¬ v 71 := u4x3 h.g5.c932 b29 b33 b60
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  have b6 : ¬ v 6 := u4x0 h.g0.c201 (neg2 b8) (neg2 b31) (neg2 b32)
  have b61 : v 61 := u4x2 (d2979 v h) b30 b71 b33
  exact u3x3 h.g7.c1414 (neg2 b89) (neg2 b61) b6

theorem d4185 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 47 ∨ v 45 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b33 : ¬ v 33 := u4x0 (d4179 v h) b45 (neg2 b89) b63
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b90 : ¬ v 90 := u5x0 (d4151 v h) b47 b77 (neg2 b89) (neg2 b8)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b31 : ¬ v 31 := u5x0 (d4184 v h) (neg2 b91) b33 (neg2 b89) (neg2 b8)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b48 : v 48 := u4x2 h.g6.c1191 b45 b63 b49
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b11 : ¬ v 11 := u3x1 (d1793 v h) (neg2 b44) (neg2 b48)
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b14 : ¬ v 14 := u4x1 h.g0.c207 (neg2 b8) (neg2 b32) (neg2 b35)
  have b29 : ¬ v 29 := u3x2 (d1815 v h) (neg2 b8) (neg2 b32)
  have b6 : v 6 := u4x0 h.g4.c705 b63 b12 b14
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  exact u4x4 (d1740 v h) (neg2 b62) b11 (neg2 b8) (neg2 b6)

theorem d4186 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 45 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b33 : ¬ v 33 := u4x0 (d4179 v h) b45 (neg2 b89) b63
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b90 : ¬ v 90 := u5x0 (d4151 v h) b47 b77 (neg2 b89) (neg2 b8)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b31 : ¬ v 31 := u5x0 (d4184 v h) (neg2 b91) b33 (neg2 b89) (neg2 b8)
  have b49 : v 49 := u5x0 (d4185 v h) b47 b45 (neg2 b89) b63
  have b66 : v 66 := u7x2 (d4183 v h) b31 (neg2 b49) b47 b45 (neg2 b89) b63
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b68 : ¬ v 68 := u4x3 (d3811 v h) (neg2 b89) (neg2 b66) b47
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b46 : v 46 := u4x0 h.g6.c1231 b47 (neg2 b76) b68
  exact u7x7 (d3402 v h) b31 (neg2 b46) (neg2 b89) (neg2 b91) (neg2 b49) b69 b63

theorem d4187 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 33 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b66 : v 66 := u2x1 h.g7.c1421 (neg2 b90)
  have b7 : v 7 := u2x1 (d1887 v h) (neg2 b90)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  have b68 : ¬ v 68 := u4x3 (d3819 v h) (neg2 b89) (neg2 b23) (neg2 b62)
  have b32 : v 32 := u4x0 h.g5.c1015 b33 (neg2 b70) b68
  have b6 : v 6 := u6x2 (d3315 v h) (neg2 b32) b33 (neg2 b5) b87 (neg2 b7)
  exact u4x4 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d4188 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 49 ∨ ¬ v 91 ∨ v 77 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : ¬ v 43 := u3x0 (d1830 v h) (neg2 b49) (neg2 b14)
  have b46 : ¬ v 46 := u4x2 h.g1.c249 (neg2 b8) (neg2 b14) (neg2 b49)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  exact u3x3 h.g8.c1447 b75 b76 b77

end Cached8101.ThreeBackup
