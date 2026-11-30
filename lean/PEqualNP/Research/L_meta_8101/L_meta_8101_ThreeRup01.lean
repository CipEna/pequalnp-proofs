import PEqualNP.Research.L_meta_8101.L_meta_8101_ThreeRup00

namespace Cached8101.ThreeBackup

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d1916 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 68 ∨ v 69 ∨ v 32 ∨ v 31 ∨ ¬ v 52 ∨ v 35 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b22 : ¬ v 22 := u4x0 h.g2.c443 (neg2 b24) (neg2 b50) (neg2 b52)
  have b66 : v 66 := u4x1 h.g5.c999 b32 (neg2 b70) b35
  exact u2x2 (d1874 v h) (neg2 b66) b22

theorem d1917 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 6 ∨ ¬ v 47 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b54 : ¬ v 54 := u4x0 (d1909 v h) (neg2 b47) (neg2 b50) (neg2 b29)
  have b33 : v 33 := u5x0 (d1915 v h) b6 (neg2 b29) b54 (neg2 b50)
  have b43 : ¬ v 43 := u4x2 h.g2.c487 (neg2 b29) (neg2 b33) (neg2 b47)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b12 : ¬ v 12 := u3x1 (d1817 v h) (neg2 b34) (neg2 b29)
  have b48 : ¬ v 48 := u4x3 h.g2.c502 (neg2 b33) (neg2 b34) (neg2 b47)
  have b55 : ¬ v 55 := u4x3 h.g2.c509 (neg2 b29) (neg2 b34) (neg2 b50)
  have b65 : v 65 := u3x1 (d1861 v h) b12 b6
  have b14 : v 14 := u3x0 (d1863 v h) b12 b6
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  have b56 : ¬ v 56 := u3x0 (d1836 v h) (neg2 b14) (neg2 b50)
  have b51 : v 51 := u4x0 h.g7.c1288 b54 b55 b61
  have b52 : v 52 := u4x0 h.g7.c1317 b54 b55 b56
  have b53 : v 53 := u4x0 h.g7.c1344 b54 b55 b56
  have b7 : ¬ v 7 := u3x1 (d1797 v h) (neg2 b51) (neg2 b53)
  have b30 : ¬ v 30 := u4x1 h.g2.c505 (neg2 b29) (neg2 b50) (neg2 b51)
  have b31 : ¬ v 31 := u4x1 h.g2.c506 (neg2 b29) (neg2 b50) (neg2 b52)
  have b32 : ¬ v 32 := u4x1 h.g2.c507 (neg2 b29) (neg2 b50) (neg2 b53)
  have b8 : ¬ v 8 := u3x0 (d1833 v h) (neg2 b53) (neg2 b50)
  have b90 : ¬ v 90 := u2x0 (d1887 v h) b7
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b68 : v 68 := u3x0 (d1870 v h) b12 b8
  have b89 : ¬ v 89 := u8x0 (d1916 v h) (neg2 b68) b69 b32 b31 (neg2 b52) b35 (neg2 b50)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b18 : v 18 := u4x0 (d1911 v h) b90 (neg2 b64) (neg2 b65)
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b15 : ¬ v 15 := u4x0 h.g1.c360 (neg2 b18) (neg2 b50) (neg2 b53)
  have b92 : ¬ v 92 := u3x0 h.g8.c1441 (neg2 b71) b32
  have b19 : v 19 := u4x1 h.g4.c773 b15 (neg2 b64) (neg2 b65)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b46 : ¬ v 46 := u4x2 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b47)
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b22 : ¬ v 22 := u4x0 h.g2.c443 (neg2 b24) (neg2 b50) (neg2 b52)
  have b66 : v 66 := u4x1 h.g6.c1217 b46 b48 (neg2 b77)
  exact u2x2 (d1874 v h) (neg2 b66) b22

theorem d1918 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 14 ∨ v 34 ∨ v 54 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b56 : ¬ v 56 := u3x0 (d1836 v h) (neg2 b14) (neg2 b50)
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  have b52 : v 52 := u4x0 h.g7.c1317 b54 b55 b56
  have b53 : v 53 := u4x0 h.g7.c1344 b54 b55 b56
  have b31 : ¬ v 31 := u4x1 h.g2.c506 (neg2 b29) (neg2 b50) (neg2 b52)
  have b32 : ¬ v 32 := u4x1 h.g2.c507 (neg2 b29) (neg2 b50) (neg2 b53)
  have b63 : v 63 := u4x1 h.g5.c975 b31 b34 b35
  have b66 : v 66 := u4x1 h.g5.c1002 b32 b34 b35
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  exact u3x3 (d1607 v h) (neg2 b66) (neg2 b15) (neg2 b16)

theorem d1919 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 55 ∨ v 35 ∨ ¬ v 65 ∨ v 34 ∨ ¬ v 33 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b19 : ¬ v 19 := u4x1 h.g1.c298 (neg2 b15) (neg2 b29) (neg2 b33)
  have b20 : ¬ v 20 := u4x1 h.g1.c362 (neg2 b15) (neg2 b50) (neg2 b55)
  have b66 : ¬ v 66 := u3x0 (d1607 v h) (neg2 b15) (neg2 b16)
  have b18 : v 18 := u4x0 h.g4.c830 b19 b20 (neg2 b65)
  have b32 : v 32 := u4x0 h.g5.c1002 b66 b34 b35
  exact u4x4 h.g1.c297 (neg2 b15) (neg2 b18) (neg2 b29) (neg2 b32)

theorem d1920 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 64 ∨ v 52 ∨ v 12 ∨ v 34 ∨ ¬ v 33 ∨ v 6 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b14 : v 14 := u3x0 (d1863 v h) b12 b6
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  have b65 : v 65 := u3x1 (d1861 v h) b12 b6
  have b32 : v 32 := u4x0 h.g5.c1002 b66 b34 b35
  have b18 : v 18 := u4x0 h.g4.c809 b66 (neg2 b64) (neg2 b65)
  have b19 : ¬ v 19 := u4x1 h.g1.c310 (neg2 b18) (neg2 b32) (neg2 b33)
  have b15 : ¬ v 15 := u4x0 h.g1.c297 (neg2 b18) (neg2 b29) (neg2 b32)
  exact u6x6 (d1899 v h) b12 b19 b15 b6 b52 (neg2 b50)

theorem d1921 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 34 ∨ v 6 ∨ v 54 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u5x0 (d1915 v h) b6 (neg2 b29) b54 (neg2 b50)
  have b65 : v 65 := u3x1 (d1861 v h) b12 b6
  have b14 : v 14 := u3x0 (d1863 v h) b12 b6
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  have b55 : v 55 := u6x0 (d1918 v h) (neg2 b14) b34 b54 (neg2 b50) (neg2 b29)
  have b63 : ¬ v 63 := u8x0 (d1919 v h) (neg2 b55) b35 (neg2 b65) b34 (neg2 b33) (neg2 b50) (neg2 b29)
  have b31 : v 31 := u4x0 h.g5.c975 b63 b34 b35
  have b52 : ¬ v 52 := u4x3 h.g2.c506 (neg2 b29) (neg2 b31) (neg2 b50)
  have b64 : v 64 := u6x3 (d1694 v h) (neg2 b50) (neg2 b31) (neg2 b14) b63 (neg2 b29)
  have b66 : v 66 := u9x0 (d1920 v h) (neg2 b64) b52 b12 b34 (neg2 b33) b6 (neg2 b50) (neg2 b29)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b24 : ¬ v 24 := u4x1 h.g1.c380 (neg2 b22) (neg2 b29) (neg2 b31)
  have b27 : ¬ v 27 := u4x1 h.g2.c446 (neg2 b22) (neg2 b50) (neg2 b55)
  have b28 : ¬ v 28 := u3x0 (d1812 v h) (neg2 b14) (neg2 b22)
  exact u4x4 h.g4.c894 b24 b63 b27 b28

theorem d1922 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 56 ∨ ¬ v 31 ∨ ¬ v 12 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b24 : ¬ v 24 := u4x1 h.g1.c380 (neg2 b22) (neg2 b29) (neg2 b31)
  have b28 : ¬ v 28 := u4x1 h.g2.c447 (neg2 b22) (neg2 b50) (neg2 b56)
  have b27 : ¬ v 27 := u3x0 (d1811 v h) (neg2 b22) (neg2 b12)
  exact u4x4 h.g5.c903 b24 (neg2 b66) b27 b28

theorem d1923 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 64 ∨ ¬ v 12 ∨ v 34 ∨ ¬ v 33 ∨ v 54 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b52 : ¬ v 52 := u4x3 h.g2.c506 (neg2 b29) (neg2 b31) (neg2 b50)
  have b56 : v 56 := u4x3 h.g7.c1317 b52 b54 b55
  have b65 : v 65 := u4x3 h.g7.c1315 b52 b54 b55
  have b35 : ¬ v 35 := u4x1 h.g2.c510 (neg2 b29) (neg2 b50) (neg2 b56)
  have b66 : ¬ v 66 := u6x0 (d1922 v h) (neg2 b56) (neg2 b31) (neg2 b12) (neg2 b50) (neg2 b29)
  have b32 : v 32 := u4x0 h.g5.c1002 b66 b34 b35
  have b18 : v 18 := u4x0 h.g4.c809 b66 (neg2 b64) (neg2 b65)
  have b19 : ¬ v 19 := u4x1 h.g1.c310 (neg2 b18) (neg2 b32) (neg2 b33)
  have b15 : ¬ v 15 := u4x0 h.g1.c297 (neg2 b18) (neg2 b29) (neg2 b32)
  exact u4x4 h.g4.c773 b15 b19 (neg2 b64) (neg2 b65)

theorem d1924 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 66 ∨ v 31 ∨ ¬ v 64 ∨ v 55 ∨ v 34 ∨ v 54 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b56 : v 56 := u4x3 h.g7.c1317 b52 b54 b55
  have b18 : v 18 := u7x0 (d1745 v h) (neg2 b64) (neg2 b56) b66 b55 b52 (neg2 b50)
  have b35 : ¬ v 35 := u4x1 h.g2.c510 (neg2 b29) (neg2 b50) (neg2 b56)
  have b63 : v 63 := u4x1 h.g5.c975 b31 b34 b35
  have b32 : v 32 := u4x0 h.g5.c1002 b66 b34 b35
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  exact u4x4 h.g1.c297 (neg2 b15) (neg2 b18) (neg2 b29) (neg2 b32)

theorem d1925 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 66 ∨ v 31 ∨ ¬ v 12 ∨ v 34 ∨ ¬ v 33 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b35 : ¬ v 35 := u4x1 h.g2.c510 (neg2 b29) (neg2 b50) (neg2 b56)
  have b63 : v 63 := u4x1 h.g5.c975 b31 b34 b35
  have b32 : v 32 := u4x0 h.g5.c1002 b66 b34 b35
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b19 : ¬ v 19 := u4x1 h.g1.c298 (neg2 b15) (neg2 b29) (neg2 b33)
  have b20 : ¬ v 20 := u3x0 (d1805 v h) (neg2 b12) (neg2 b15)
  have b21 : ¬ v 21 := u4x1 h.g1.c363 (neg2 b15) (neg2 b50) (neg2 b56)
  have b18 : ¬ v 18 := u4x1 h.g1.c297 (neg2 b15) (neg2 b29) (neg2 b32)
  exact u4x4 h.g4.c831 b18 b19 b20 b21

theorem d1926 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 6 ∨ ¬ v 47 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b54 : ¬ v 54 := u4x0 (d1909 v h) (neg2 b47) (neg2 b50) (neg2 b29)
  have b33 : v 33 := u5x0 (d1915 v h) b6 (neg2 b29) b54 (neg2 b50)
  have b34 : ¬ v 34 := u5x0 (d1917 v h) b6 (neg2 b47) (neg2 b50) (neg2 b29)
  have b12 : v 12 := u6x0 (d1921 v h) b34 b6 b54 (neg2 b50) (neg2 b29)
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b14 : ¬ v 14 := u6x1 (d1918 v h) b55 b34 b54 (neg2 b50) (neg2 b29)
  have b64 : v 64 := u3x1 (d1857 v h) b14 b6
  have b31 : ¬ v 31 := u8x0 (d1923 v h) (neg2 b64) (neg2 b12) b34 (neg2 b33) b54 (neg2 b50) (neg2 b29)
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b52 : v 52 := u9x0 (d1924 v h) b66 b31 (neg2 b64) b55 b34 b54 (neg2 b50) (neg2 b29)
  have b56 : ¬ v 56 := u8x0 (d1925 v h) b66 b31 (neg2 b12) b34 (neg2 b33) (neg2 b50) (neg2 b29)
  have b51 : v 51 := u4x0 h.g7.c1290 b54 b55 b56
  have b53 : v 53 := u4x0 h.g7.c1344 b54 b55 b56
  have b30 : ¬ v 30 := u4x1 h.g2.c505 (neg2 b29) (neg2 b50) (neg2 b51)
  have b32 : ¬ v 32 := u4x1 h.g2.c507 (neg2 b29) (neg2 b50) (neg2 b53)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b35 : v 35 := u4x3 h.g5.c1002 b32 b66 b34
  have b71 : ¬ v 71 := u4x3 h.g5.c1001 b32 b66 b34
  have b49 : ¬ v 49 := u4x3 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b47)
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b91 : ¬ v 91 := u3x0 h.g8.c1433 (neg2 b70) b32
  have b88 : ¬ v 88 := u3x0 h.g7.c1408 (neg2 b70) b31
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b46 : v 46 := u5x0 (d1587 v h) b66 b49 (neg2 b12) (neg2 b92)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b45 : ¬ v 45 := u4x0 h.g3.c579 (neg2 b46) (neg2 b52) (neg2 b53)
  have b44 : ¬ v 44 := u4x0 h.g3.c575 (neg2 b46) (neg2 b51) (neg2 b53)
  have b18 : v 18 := u4x0 h.g4.c809 b66 (neg2 b64) (neg2 b65)
  have b16 : ¬ v 16 := u4x0 h.g1.c365 (neg2 b18) (neg2 b51) (neg2 b53)
  exact u9x9 (d1530 v h) b59 b6 b45 b16 (neg2 b46) b44 (neg2 b65) b87 (neg2 b18)

theorem d1927 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 47 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b54 : ¬ v 54 := u4x0 (d1909 v h) (neg2 b47) (neg2 b50) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b34 : ¬ v 34 := u5x0 (d1917 v h) b6 (neg2 b47) (neg2 b50) (neg2 b29)
  have b12 : v 12 := u6x0 (d1921 v h) b34 b6 b54 (neg2 b50) (neg2 b29)
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b14 : ¬ v 14 := u6x1 (d1918 v h) b55 b34 b54 (neg2 b50) (neg2 b29)
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  have b66 : v 66 := u5x0 (d1926 v h) b6 (neg2 b47) (neg2 b50) (neg2 b29)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b27 : ¬ v 27 := u3x0 (d1811 v h) (neg2 b22) (neg2 b12)
  have b51 : ¬ v 51 := u4x3 h.g2.c442 (neg2 b22) (neg2 b23) (neg2 b50)
  have b78 : ¬ v 78 := u2x0 (d1884 v h) b51
  have b61 : v 61 := u4x3 h.g6.c1282 b51 b54 b59
  have b56 : v 56 := u4x3 h.g7.c1290 b51 b54 b55
  have b80 : ¬ v 80 := u4x3 h.g7.c1289 b51 b54 b55
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b89 : ¬ v 89 := u3x0 h.g7.c1414 (neg2 b61) b6
  have b28 : ¬ v 28 := u4x1 h.g2.c447 (neg2 b22) (neg2 b50) (neg2 b56)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b24 : v 24 := u4x0 h.g5.c903 (neg2 b66) b27 b28
  have b52 : v 52 := u3x2 h.g7.c1411 (neg2 b88) (neg2 b79)
  exact u4x4 h.g2.c443 (neg2 b22) (neg2 b24) (neg2 b50) (neg2 b52)

theorem d1928 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 47 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : v 6 := u4x0 (d1927 v h) (neg2 b47) (neg2 b50) (neg2 b29)
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  have b31 : ¬ v 31 := u3x0 (d1814 v h) (neg2 b6) (neg2 b29)
  have b54 : ¬ v 54 := u4x0 (d1909 v h) (neg2 b47) (neg2 b50) (neg2 b29)
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b56 : v 56 := u4x3 h.g7.c1317 b52 b54 b55
  have b35 : ¬ v 35 := u4x1 h.g2.c510 (neg2 b29) (neg2 b50) (neg2 b56)
  have b33 : v 33 := u4x1 h.g5.c993 b31 b34 b35
  have b63 : v 63 := u4x1 h.g5.c975 b31 b34 b35
  have b66 : v 66 := u8x1 (d1925 v h) (neg2 b56) b31 (neg2 b12) b34 (neg2 b33) (neg2 b50) (neg2 b29)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  exact u3x3 (d1607 v h) (neg2 b66) (neg2 b15) (neg2 b16)

theorem d1929 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  exact u3x3 (d1607 v h) (neg2 b66) (neg2 b15) (neg2 b16)

theorem d1930 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 66 ∨ ¬ v 47 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u4x0 (d1927 v h) (neg2 b47) (neg2 b50) (neg2 b29)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x1 (d1808 v h) (neg2 b22) (neg2 b6)
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  have b54 : ¬ v 54 := u4x0 (d1909 v h) (neg2 b47) (neg2 b50) (neg2 b29)
  have b56 : ¬ v 56 := u4x3 h.g2.c510 (neg2 b29) (neg2 b35) (neg2 b50)
  have b28 : ¬ v 28 := u4x1 h.g1.c384 (neg2 b22) (neg2 b29) (neg2 b35)
  have b55 : v 55 := u4x2 h.g7.c1317 b52 b54 b56
  have b27 : v 27 := u4x2 h.g5.c903 b24 (neg2 b66) b28
  exact u4x4 h.g2.c446 (neg2 b22) (neg2 b27) (neg2 b50) (neg2 b55)

theorem d1931 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 47 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : v 6 := u4x0 (d1927 v h) (neg2 b47) (neg2 b50) (neg2 b29)
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  have b31 : ¬ v 31 := u3x0 (d1814 v h) (neg2 b6) (neg2 b29)
  have b54 : ¬ v 54 := u4x0 (d1909 v h) (neg2 b47) (neg2 b50) (neg2 b29)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x1 (d1808 v h) (neg2 b22) (neg2 b6)
  have b63 : ¬ v 63 := u2x0 (d1929 v h) (neg2 b66)
  have b35 : ¬ v 35 := u5x0 (d1930 v h) (neg2 b66) (neg2 b47) (neg2 b50) (neg2 b29)
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b55 : ¬ v 55 := u4x3 h.g2.c509 (neg2 b29) (neg2 b34) (neg2 b50)
  have b27 : ¬ v 27 := u4x1 h.g1.c383 (neg2 b22) (neg2 b29) (neg2 b34)
  have b56 : v 56 := u4x3 h.g7.c1317 b52 b54 b55
  have b28 : v 28 := u4x3 h.g4.c894 b24 b63 b27
  exact u4x4 h.g2.c447 (neg2 b22) (neg2 b28) (neg2 b50) (neg2 b56)

theorem d1932 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 74 ∨ ¬ v 8 ∨ ¬ v 34 ∨ v 66 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b39 : ¬ v 39 := u3x1 (d1821 v h) (neg2 b36) (neg2 b8)
  have b41 : ¬ v 41 := u4x3 h.g2.c467 (neg2 b29) (neg2 b34) (neg2 b36)
  exact u4x4 h.g6.c1109 b39 b66 b41 (neg2 b74)

theorem d1933 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 45 ∨ ¬ v 19 ∨ ¬ v 18 ∨ v 63 ∨ v 53 ∨ ¬ v 8 ∨ v 80 ∨ ¬ v 34 ∨ v 66 ∨ ¬ v 6 ∨ ¬ v 47 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b46 : ¬ v 46 := u4x2 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b47)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b48 : v 48 := u4x2 h.g6.c1191 b45 b63 b49
  have b76 : ¬ v 76 := u4x2 h.g6.c1188 b45 b63 b49
  have b43 : ¬ v 43 := u4x2 h.g2.c488 (neg2 b29) (neg2 b34) (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b92 : ¬ v 92 := u3x0 h.g8.c1443 (neg2 b77) b46
  have b89 : ¬ v 89 := u3x0 h.g7.c1418 (neg2 b77) b45
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b79 : ¬ v 79 := u3x1 h.g8.c1436 (neg2 b91) b53
  have b60 : ¬ v 60 := u5x0 (d1724 v h) (neg2 b8) (neg2 b88) (neg2 b6) (neg2 b91)
  have b73 : ¬ v 73 := u5x0 (d1729 v h) (neg2 b8) (neg2 b88) (neg2 b6) (neg2 b91)
  have b78 : v 78 := u3x0 h.g8.c1448 b79 b80
  have b72 : ¬ v 72 := u2x1 (d1616 v h) (neg2 b78)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b36 : ¬ v 36 := u6x0 (d1932 v h) (neg2 b74) (neg2 b8) (neg2 b34) b66 (neg2 b29)
  have b40 : v 40 := u4x1 h.g5.c1040 b36 b60 (neg2 b74)
  have b39 : ¬ v 39 := u4x2 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b40)
  have b41 : ¬ v 41 := u4x1 h.g3.c544 (neg2 b40) (neg2 b47) (neg2 b48)
  exact u4x4 h.g6.c1109 b39 b66 b41 (neg2 b74)

theorem d1934 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 39 ∨ v 36 ∨ ¬ v 49 ∨ v 63 ∨ v 70 ∨ v 32 ∨ ¬ v 8 ∨ ¬ v 34 ∨ v 66 ∨ ¬ v 6 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b72 : ¬ v 72 := u2x0 (d1876 v h) b36
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b42 : v 42 := u6x0 (d1725 v h) b41 (neg2 b8) (neg2 b6) b63 b66
  have b74 : ¬ v 74 := u4x3 h.g6.c1109 b39 b66 b41
  have b40 : ¬ v 40 := u4x0 h.g3.c545 (neg2 b42) (neg2 b47) (neg2 b49)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b62 : v 62 := u4x3 h.g5.c1045 b36 b40 b41
  have b91 : ¬ v 91 := u3x0 h.g8.c1434 (neg2 b73) b39
  have b11 : v 11 := u4x1 (d1740 v h) (neg2 b62) (neg2 b8) (neg2 b6)
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b30 : ¬ v 30 := u3x1 (d1781 v h) (neg2 b11) (neg2 b34)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d1935 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 39 ∨ v 36 ∨ ¬ v 49 ∨ v 70 ∨ v 32 ∨ ¬ v 8 ∨ ¬ v 34 ∨ v 66 ∨ ¬ v 6 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b91 : ¬ v 91 := u3x0 h.g8.c1434 (neg2 b73) b39
  have b42 : v 42 := u4x3 h.g6.c1107 b39 b66 (neg2 b73)
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b40 : ¬ v 40 := u4x0 h.g3.c545 (neg2 b42) (neg2 b47) (neg2 b49)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b62 : v 62 := u4x3 h.g5.c1042 b36 b40 (neg2 b73)
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b11 : v 11 := u4x1 (d1740 v h) (neg2 b62) (neg2 b8) (neg2 b6)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  exact u3x3 (d1781 v h) (neg2 b11) (neg2 b30) (neg2 b34)

theorem d1936 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 36 ∨ v 75 ∨ ¬ v 49 ∨ v 46 ∨ v 45 ∨ v 63 ∨ v 70 ∨ v 32 ∨ ¬ v 8 ∨ ¬ v 34 ∨ v 66 ∨ ¬ v 6 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b72 : ¬ v 72 := u2x0 (d1876 v h) b36
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b41 : v 41 := u12x0 (d1934 v h) b39 b36 (neg2 b49) b63 b70 b32 (neg2 b8) (neg2 b34) b66 (neg2 b6) (neg2 b47)
  have b73 : ¬ v 73 := u11x0 (d1935 v h) b39 b36 (neg2 b49) b70 b32 (neg2 b8) (neg2 b34) b66 (neg2 b6) (neg2 b47)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b92 : ¬ v 92 := u3x0 h.g8.c1442 (neg2 b74) b39
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b48 : v 48 := u4x2 h.g6.c1190 b45 b63 (neg2 b77)
  have b89 : ¬ v 89 := u3x0 h.g7.c1418 (neg2 b77) b45
  have b42 : ¬ v 42 := u4x1 h.g3.c546 (neg2 b41) (neg2 b48) (neg2 b49)
  have b40 : ¬ v 40 := u4x0 h.g3.c544 (neg2 b41) (neg2 b47) (neg2 b48)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b60 : v 60 := u4x2 h.g5.c1041 b36 b40 b42
  exact u5x5 (d1724 v h) (neg2 b60) (neg2 b8) (neg2 b88) (neg2 b6) (neg2 b91)

theorem d1937 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 38 ∨ v 40 ∨ v 36 ∨ v 75 ∨ v 46 ∨ v 45 ∨ v 87 ∨ ¬ v 8 ∨ v 90 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b60 : v 60 := u4x2 h.g5.c1040 b36 b40 (neg2 b74)
  have b89 : ¬ v 89 := u3x0 h.g7.c1417 (neg2 b74) b38
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b91 : ¬ v 91 := u5x4 (d1724 v h) (neg2 b60) (neg2 b8) (neg2 b88) (neg2 b6)
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  exact u3x3 h.g8.c1443 (neg2 b92) (neg2 b77) b46

theorem d1938 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 75 ∨ ¬ v 49 ∨ v 45 ∨ ¬ v 19 ∨ ¬ v 18 ∨ v 63 ∨ v 70 ∨ v 32 ∨ ¬ v 8 ∨ ¬ v 34 ∨ v 66 ∨ v 31 ∨ ¬ v 6 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b46 : ¬ v 46 := u4x2 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b47)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b72 : ¬ v 72 := u2x0 (d1876 v h) b36
  have b39 : v 39 := u14x0 (d1936 v h) b36 b75 (neg2 b49) b46 b45 b63 b70 b32 (neg2 b8) (neg2 b34) b66 (neg2 b6) (neg2 b47)
  have b40 : ¬ v 40 := u4x3 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39)
  have b38 : ¬ v 38 := u4x2 h.g0.c222 (neg2 b6) (neg2 b8) (neg2 b39)
  have b74 : ¬ v 74 := u11x0 (d1937 v h) b38 b40 b36 b75 b46 b45 b87 (neg2 b8) b90 (neg2 b6)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b62 : v 62 := u4x3 h.g5.c1042 b36 b40 (neg2 b73)
  have b88 : ¬ v 88 := u3x0 h.g7.c1409 (neg2 b73) b38
  have b11 : v 11 := u4x1 (d1740 v h) (neg2 b62) (neg2 b8) (neg2 b6)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b30 : ¬ v 30 := u3x1 (d1781 v h) (neg2 b11) (neg2 b34)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d1939 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 8 ∨ ¬ v 56 ∨ ¬ v 34 ∨ v 66 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b39 : ¬ v 39 := u3x1 (d1821 v h) (neg2 b36) (neg2 b8)
  have b42 : ¬ v 42 := u4x1 h.g3.c552 (neg2 b36) (neg2 b50) (neg2 b56)
  have b41 : ¬ v 41 := u4x3 h.g2.c467 (neg2 b29) (neg2 b34) (neg2 b36)
  exact u4x4 h.g6.c1110 b39 b66 b41 b42

theorem d1940 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 34 ∨ ¬ v 47 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b66 : ¬ v 66 := u4x0 (d1931 v h) (neg2 b47) (neg2 b50) (neg2 b29)
  have b6 : v 6 := u4x0 (d1927 v h) (neg2 b47) (neg2 b50) (neg2 b29)
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  have b54 : ¬ v 54 := u4x0 (d1909 v h) (neg2 b47) (neg2 b50) (neg2 b29)
  have b55 : ¬ v 55 := u4x3 h.g2.c509 (neg2 b29) (neg2 b34) (neg2 b50)
  have b56 : v 56 := u4x3 h.g7.c1317 b52 b54 b55
  have b12 : ¬ v 12 := u4x0 (d1928 v h) (neg2 b47) (neg2 b50) (neg2 b29)
  have b14 : ¬ v 14 := u3x1 (d1836 v h) (neg2 b56) (neg2 b50)
  have b8 : v 8 := u3x2 (d1872 v h) b14 b12
  have b36 : ¬ v 36 := u7x0 (d1939 v h) (neg2 b8) (neg2 b56) (neg2 b34) b66 (neg2 b50) (neg2 b29)
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b68 : v 68 := u4x3 h.g7.c1342 b53 b54 b55
  have b35 : ¬ v 35 := u4x1 h.g2.c510 (neg2 b29) (neg2 b50) (neg2 b56)
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b67 : v 67 := u4x2 h.g5.c996 b32 b66 b35
  have b70 : ¬ v 70 := u4x2 h.g5.c999 b32 b66 b35
  have b65 : v 65 := u4x3 h.g7.c1315 b52 b54 b55
  have b80 : ¬ v 80 := u4x3 h.g7.c1316 b52 b54 b55
  have b31 : ¬ v 31 := u3x0 (d1814 v h) (neg2 b6) (neg2 b29)
  have b64 : v 64 := u4x2 h.g5.c969 b31 b63 b35
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b18 : v 18 := u7x0 (d1745 v h) (neg2 b64) (neg2 b56) b66 b55 b52 (neg2 b50)
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b26 : v 26 := u4x1 h.g4.c854 b22 (neg2 b67) (neg2 b68)
  have b19 : v 19 := u4x1 h.g4.c773 b15 (neg2 b64) (neg2 b65)
  have b45 : ¬ v 45 := u4x2 h.g2.c433 (neg2 b24) (neg2 b26) (neg2 b47)
  have b49 : v 49 := u13x0 (d1933 v h) b45 (neg2 b19) (neg2 b18) b63 b53 (neg2 b8) b80 (neg2 b34) b66 (neg2 b6) (neg2 b47) (neg2 b29)
  have b43 : ¬ v 43 := u4x0 h.g3.c573 (neg2 b49) (neg2 b50) (neg2 b56)
  have b75 : v 75 := u15x1 (d1938 v h) b36 (neg2 b49) b45 (neg2 b19) (neg2 b18) b63 b70 b32 (neg2 b8) (neg2 b34) b66 b31 (neg2 b6) (neg2 b47)
  exact u2x2 (d1877 v h) (neg2 b75) b43

theorem d1941 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 47 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b12 : ¬ v 12 := u4x0 (d1928 v h) (neg2 b47) (neg2 b50) (neg2 b29)
  have b6 : v 6 := u4x0 (d1927 v h) (neg2 b47) (neg2 b50) (neg2 b29)
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  have b54 : ¬ v 54 := u4x0 (d1909 v h) (neg2 b47) (neg2 b50) (neg2 b29)
  have b55 : ¬ v 55 := u4x3 h.g2.c509 (neg2 b29) (neg2 b34) (neg2 b50)
  have b56 : v 56 := u4x3 h.g7.c1317 b52 b54 b55
  have b65 : v 65 := u4x3 h.g7.c1315 b52 b54 b55
  have b14 : ¬ v 14 := u3x1 (d1836 v h) (neg2 b56) (neg2 b50)
  have b8 : v 8 := u3x2 (d1872 v h) b14 b12
  have b63 : v 63 := u5x0 (d1940 v h) (neg2 b34) (neg2 b47) (neg2 b50) (neg2 b29)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b20 : ¬ v 20 := u4x1 h.g1.c299 (neg2 b15) (neg2 b29) (neg2 b34)
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  exact u4x4 h.g4.c821 b18 (neg2 b63) b20 (neg2 b65)

theorem d1942 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 64 ∨ ¬ v 35 ∨ ¬ v 8 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b21 : ¬ v 21 := u4x1 h.g1.c300 (neg2 b15) (neg2 b29) (neg2 b35)
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  exact u4x4 h.g4.c819 b18 (neg2 b63) (neg2 b64) b21

theorem d1943 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 45 ∨ v 63 ∨ ¬ v 55 ∨ ¬ v 35 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b48 : ¬ v 48 := u4x1 h.g3.c572 (neg2 b43) (neg2 b50) (neg2 b55)
  have b49 : ¬ v 49 := u4x3 h.g2.c489 (neg2 b29) (neg2 b35) (neg2 b43)
  exact u4x4 h.g6.c1191 b45 b63 b48 b49

theorem d1945 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 48 ∨ ¬ v 19 ∨ ¬ v 18 ∨ v 63 ∨ v 36 ∨ v 79 ∨ ¬ v 35 ∨ v 53 ∨ ¬ v 8 ∨ v 90 ∨ v 52 ∨ ¬ v 6 ∨ ¬ v 47 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b72 : ¬ v 72 := u2x0 (d1876 v h) b36
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b89 : ¬ v 89 := u3x0 h.g7.c1419 (neg2 b80) b52
  have b92 : ¬ v 92 := u3x0 h.g8.c1444 (neg2 b80) b53
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b60 : ¬ v 60 := u5x0 (d1724 v h) (neg2 b8) (neg2 b88) (neg2 b6) (neg2 b91)
  have b73 : ¬ v 73 := u5x0 (d1729 v h) (neg2 b8) (neg2 b88) (neg2 b6) (neg2 b91)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b41 : v 41 := u11x0 (d1730 v h) (neg2 b19) (neg2 b35) b73 b60 (neg2 b8) (neg2 b6) (neg2 b18) b63 (neg2 b30) (neg2 b29)
  have b40 : v 40 := u4x1 h.g5.c1040 b36 b60 (neg2 b74)
  exact u4x4 h.g3.c544 (neg2 b40) (neg2 b41) (neg2 b47) (neg2 b48)

theorem d1946 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 92 ∨ ¬ v 89 ∨ ¬ v 8 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b39 : v 39 := u3x2 h.g8.c1442 (neg2 b92) (neg2 b74)
  have b38 : v 38 := u3x2 h.g7.c1417 (neg2 b89) (neg2 b74)
  exact u4x4 h.g0.c222 (neg2 b6) (neg2 b8) (neg2 b38) (neg2 b39)

theorem d1947 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 43 ∨ v 46 ∨ ¬ v 19 ∨ v 45 ∨ ¬ v 18 ∨ v 87 ∨ v 36 ∨ v 79 ∨ ¬ v 55 ∨ v 32 ∨ ¬ v 8 ∨ v 66 ∨ v 52 ∨ v 31 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b72 : ¬ v 72 := u2x0 (d1876 v h) b36
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b88 : ¬ v 88 := u3x0 h.g7.c1408 (neg2 b70) b31
  have b91 : ¬ v 91 := u3x0 h.g8.c1433 (neg2 b70) b32
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b80 : ¬ v 80 := u3x1 h.g7.c1419 (neg2 b89) b52
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b78 : v 78 := u3x0 h.g8.c1448 b79 b80
  have b51 : v 51 := u2x1 (d1884 v h) (neg2 b78)
  have b11 : ¬ v 11 := u3x1 (d1799 v h) (neg2 b51) (neg2 b55)
  have b62 : ¬ v 62 := u4x0 (d1740 v h) b11 (neg2 b8) (neg2 b6)
  have b74 : ¬ v 74 := u5x0 (d1946 v h) (neg2 b92) (neg2 b89) (neg2 b8) (neg2 b6)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b40 : v 40 := u4x1 h.g5.c1042 b36 (neg2 b73) b62
  have b39 : ¬ v 39 := u4x2 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b40)
  have b42 : ¬ v 42 := u7x2 (d1653 v h) b43 (neg2 b40) b77 b46 b62 b66
  exact u4x4 h.g6.c1107 b39 b66 (neg2 b73) b42

theorem d1948 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 47 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b34 : ¬ v 34 := u4x0 (d1941 v h) (neg2 b47) (neg2 b50) (neg2 b29)
  have b66 : ¬ v 66 := u4x0 (d1931 v h) (neg2 b47) (neg2 b50) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b6 : v 6 := u4x0 (d1927 v h) (neg2 b47) (neg2 b50) (neg2 b29)
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  have b31 : ¬ v 31 := u3x0 (d1814 v h) (neg2 b6) (neg2 b29)
  have b54 : ¬ v 54 := u4x0 (d1909 v h) (neg2 b47) (neg2 b50) (neg2 b29)
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b35 : v 35 := u4x3 h.g5.c1002 b32 b66 b34
  have b71 : ¬ v 71 := u4x3 h.g5.c1001 b32 b66 b34
  have b68 : v 68 := u4x3 h.g5.c1000 b32 b66 b34
  have b56 : ¬ v 56 := u4x3 h.g2.c510 (neg2 b29) (neg2 b35) (neg2 b50)
  have b55 : v 55 := u4x2 h.g7.c1317 b52 b54 b56
  have b64 : v 64 := u4x2 h.g7.c1311 b52 b54 b56
  have b79 : ¬ v 79 := u4x2 h.g7.c1314 b52 b54 b56
  have b67 : v 67 := u4x2 h.g7.c1320 b53 b66 b56
  have b36 : ¬ v 36 := u6x0 (d1741 v h) b66 (neg2 b35) (neg2 b55) (neg2 b50) (neg2 b29)
  have b63 : ¬ v 63 := u5x0 (d1942 v h) (neg2 b64) (neg2 b35) (neg2 b8) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b65 : v 65 := u4x3 h.g5.c973 b31 b63 b34
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  have b18 : v 18 := u4x0 h.g4.c809 b66 (neg2 b64) (neg2 b65)
  have b26 : v 26 := u4x1 h.g4.c854 b22 (neg2 b67) (neg2 b68)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b45 : ¬ v 45 := u4x2 h.g2.c433 (neg2 b24) (neg2 b26) (neg2 b47)
  have b19 : v 19 := u4x1 h.g4.c773 b15 (neg2 b64) (neg2 b65)
  have b46 : ¬ v 46 := u4x2 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b47)
  have b43 : ¬ v 43 := u7x0 (d1943 v h) b45 b63 (neg2 b55) (neg2 b35) (neg2 b50) (neg2 b29)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b70 : ¬ v 70 := u16x0 (d1947 v h) b43 b46 (neg2 b19) b45 (neg2 b18) b87 b36 b79 (neg2 b55) b32 (neg2 b8) b66 b52 b31 (neg2 b6)
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b48 : ¬ v 48 := u15x1 (d1945 v h) (neg2 b30) (neg2 b19) (neg2 b18) b63 b36 b79 (neg2 b35) b53 (neg2 b8) b90 b52 (neg2 b6) (neg2 b47) (neg2 b29)
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b77 : ¬ v 77 := u4x3 h.g6.c1190 b45 b63 b48
  have b92 : ¬ v 92 := u3x0 h.g8.c1444 (neg2 b80) b53
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  exact u3x3 h.g8.c1435 (neg2 b91) (neg2 b76) b46

theorem d1949 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b54 : ¬ v 54 := u4x0 (d1909 v h) (neg2 b47) (neg2 b50) (neg2 b29)
  have b6 : v 6 := u4x0 (d1927 v h) (neg2 b47) (neg2 b50) (neg2 b29)
  have b31 : ¬ v 31 := u3x0 (d1814 v h) (neg2 b6) (neg2 b29)
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  have b12 : ¬ v 12 := u4x0 (d1928 v h) (neg2 b47) (neg2 b50) (neg2 b29)
  have b66 : ¬ v 66 := u4x0 (d1931 v h) (neg2 b47) (neg2 b50) (neg2 b29)
  have b34 : ¬ v 34 := u4x0 (d1941 v h) (neg2 b47) (neg2 b50) (neg2 b29)
  have b8 : ¬ v 8 := u4x0 (d1948 v h) (neg2 b47) (neg2 b50) (neg2 b29)
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  have b56 : ¬ v 56 := u3x0 (d1836 v h) (neg2 b14) (neg2 b50)
  have b63 : v 63 := u4x1 h.g5.c975 b31 b34 b35
  have b32 : v 32 := u4x0 h.g5.c1002 b66 b34 b35
  have b64 : v 64 := u4x2 h.g7.c1311 b52 b54 b56
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b18 : ¬ v 18 := u4x1 h.g1.c297 (neg2 b15) (neg2 b29) (neg2 b32)
  have b21 : ¬ v 21 := u3x0 (d1806 v h) (neg2 b14) (neg2 b15)
  exact u4x4 h.g4.c810 b18 b66 (neg2 b64) b21

theorem d1950 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 18 ∨ v 53 ∨ ¬ v 63 ∨ v 90 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b51 : ¬ v 51 := u4x3 h.g1.c358 (neg2 b15) (neg2 b16) (neg2 b50)
  have b78 : ¬ v 78 := u2x0 (d1884 v h) b51
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b91 : ¬ v 91 := u3x0 h.g8.c1432 (neg2 b64) b18
  have b21 : v 21 := u4x3 h.g4.c810 b18 b66 (neg2 b64)
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b56 : ¬ v 56 := u4x3 h.g1.c363 (neg2 b15) (neg2 b21) (neg2 b50)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b79 : ¬ v 79 := u4x2 h.g7.c1323 b53 b66 b56
  exact u3x3 h.g8.c1448 b78 b79 b80

theorem d1951 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 64 ∨ v 18 ∨ ¬ v 63 ∨ v 52 ∨ v 8 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b65 : v 65 := u4x3 h.g7.c1309 b52 b54 b64
  have b56 : v 56 := u4x3 h.g7.c1311 b52 b54 b64
  have b20 : v 20 := u4x2 h.g4.c812 b18 b66 (neg2 b65)
  have b14 : ¬ v 14 := u3x1 (d1836 v h) (neg2 b56) (neg2 b50)
  have b12 : ¬ v 12 := u3x1 (d1805 v h) (neg2 b20) (neg2 b15)
  exact u3x3 (d1872 v h) b14 b12 b8

theorem d1952 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 63 ∨ ¬ v 6 ∨ v 8 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  have b31 : ¬ v 31 := u3x0 (d1814 v h) (neg2 b6) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b53 : ¬ v 53 := u4x3 h.g2.c507 (neg2 b29) (neg2 b32) (neg2 b50)
  have b18 : ¬ v 18 := u4x1 h.g1.c297 (neg2 b15) (neg2 b29) (neg2 b32)
  have b64 : ¬ v 64 := u6x0 (d1950 v h) b18 b53 (neg2 b63) b90 (neg2 b50)
  have b54 : v 54 := u7x0 (d1951 v h) b64 b18 (neg2 b63) b52 b8 (neg2 b50)
  have b33 : ¬ v 33 := u4x1 h.g2.c508 (neg2 b29) (neg2 b50) (neg2 b54)
  have b55 : v 55 := u9x4 (d1752 v h) b66 b69 (neg2 b15) b8 b31 b33 (neg2 b50) (neg2 b29)
  have b65 : v 65 := u4x3 h.g5.c985 b31 b33 b64
  have b20 : ¬ v 20 := u4x1 h.g1.c362 (neg2 b15) (neg2 b50) (neg2 b55)
  exact u4x4 h.g4.c812 b18 b66 b20 (neg2 b65)

theorem d1955 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 32 ∨ v 66 ∨ v 8 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b14 : ¬ v 14 := u3x1 (d1836 v h) (neg2 b56) (neg2 b50)
  have b35 : ¬ v 35 := u4x1 h.g2.c510 (neg2 b29) (neg2 b50) (neg2 b56)
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  exact u3x3 (d1817 v h) (neg2 b34) (neg2 b12) (neg2 b29)

theorem d1957 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 63 ∨ v 31 ∨ v 8 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b30 : ¬ v 30 := u4x3 h.g1.c295 (neg2 b15) (neg2 b16) (neg2 b29)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b55 : v 55 := u9x4 (d1752 v h) b66 b69 (neg2 b15) b8 b31 b33 (neg2 b50) (neg2 b29)
  have b12 : ¬ v 12 := u3x1 (d1835 v h) (neg2 b55) (neg2 b50)
  have b34 : ¬ v 34 := u4x1 h.g2.c509 (neg2 b29) (neg2 b50) (neg2 b55)
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  exact u4x4 h.g5.c964 b30 b33 b34 b61

theorem d1958 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 6 ∨ v 8 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  have b31 : ¬ v 31 := u3x0 (d1814 v h) (neg2 b6) (neg2 b29)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b51 : ¬ v 51 := u4x3 h.g1.c358 (neg2 b15) (neg2 b16) (neg2 b50)
  have b32 : ¬ v 32 := u6x0 (d1952 v h) (neg2 b63) (neg2 b6) b8 (neg2 b50) (neg2 b29)
  have b56 : ¬ v 56 := u6x0 (d1955 v h) b32 b66 b8 (neg2 b50) (neg2 b29)
  have b33 : v 33 := u6x0 (d1957 v h) (neg2 b63) b31 b8 (neg2 b50) (neg2 b29)
  have b54 : ¬ v 54 := u4x3 h.g2.c508 (neg2 b29) (neg2 b33) (neg2 b50)
  have b55 : v 55 := u4x2 h.g7.c1317 b52 b54 b56
  have b59 : v 59 := u4x2 h.g7.c1284 b51 b54 b56
  have b34 : ¬ v 34 := u4x1 h.g2.c509 (neg2 b29) (neg2 b50) (neg2 b55)
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b35 : v 35 := u4x3 h.g5.c1002 b32 b66 b34
  exact u3x3 (d1818 v h) (neg2 b14) (neg2 b35) (neg2 b29)

theorem d1959 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 6 ∨ v 8 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b63 : ¬ v 63 := u5x0 (d1958 v h) (neg2 b6) b8 (neg2 b50) (neg2 b29)
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b56 : ¬ v 56 := u4x3 h.g2.c510 (neg2 b29) (neg2 b35) (neg2 b50)
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b55 : v 55 := u4x2 h.g7.c1299 b52 b63 b56
  exact u3x3 (d1835 v h) (neg2 b55) (neg2 b12) (neg2 b50)

theorem d1960 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 8 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b31 : ¬ v 31 := u3x0 (d1814 v h) (neg2 b6) (neg2 b29)
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  have b63 : ¬ v 63 := u5x0 (d1958 v h) (neg2 b6) b8 (neg2 b50) (neg2 b29)
  have b35 : ¬ v 35 := u5x0 (d1959 v h) (neg2 b6) b8 (neg2 b50) (neg2 b29)
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b12 : ¬ v 12 := u3x1 (d1817 v h) (neg2 b34) (neg2 b29)
  have b55 : ¬ v 55 := u4x3 h.g2.c509 (neg2 b29) (neg2 b34) (neg2 b50)
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b56 : ¬ v 56 := u3x0 (d1836 v h) (neg2 b14) (neg2 b50)
  exact u4x4 h.g7.c1299 b52 b63 b55 b56

theorem d1961 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 52 ∨ v 70 ∨ v 56 ∨ v 35 ∨ ¬ v 68 ∨ v 61 ∨ v 55 ∨ v 31 ∨ v 8 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b6 : ¬ v 6 := u4x0 (d1960 v h) b8 (neg2 b50) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b47 : ¬ v 47 := u3x0 (d1949 v h) (neg2 b50) (neg2 b29)
  have b51 : v 51 := u4x0 h.g7.c1290 b54 b55 b56
  have b53 : v 53 := u4x0 h.g7.c1344 b54 b55 b56
  have b30 : ¬ v 30 := u4x1 h.g2.c505 (neg2 b29) (neg2 b50) (neg2 b51)
  have b5 : ¬ v 5 := u3x0 (d1796 v h) (neg2 b52) (neg2 b51)
  have b32 : ¬ v 32 := u4x1 h.g2.c507 (neg2 b29) (neg2 b50) (neg2 b53)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b89 : ¬ v 89 := u8x0 (d1916 v h) (neg2 b68) b69 b32 b31 (neg2 b52) b35 (neg2 b50)
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b92 : ¬ v 92 := u3x0 h.g8.c1441 (neg2 b71) b32
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b60 : ¬ v 60 := u3x1 h.g7.c1405 (neg2 b88) b5
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b44 : v 44 := u4x0 h.g6.c1174 b47 b59 b61
  have b46 : ¬ v 46 := u4x1 h.g3.c575 (neg2 b44) (neg2 b51) (neg2 b53)
  have b43 : ¬ v 43 := u4x0 h.g3.c568 (neg2 b44) (neg2 b50) (neg2 b51)
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b77 : ¬ v 77 := u4x3 h.g6.c1148 b43 b47 b60
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d1962 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 31 ∨ v 63 ∨ v 8 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u4x0 (d1960 v h) b8 (neg2 b50) (neg2 b29)
  have b12 : ¬ v 12 := u3x1 (d1817 v h) (neg2 b34) (neg2 b29)
  have b55 : ¬ v 55 := u4x3 h.g2.c509 (neg2 b29) (neg2 b34) (neg2 b50)
  have b14 : v 14 := u3x0 (d1863 v h) b12 b6
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  have b68 : v 68 := u3x0 (d1870 v h) b12 b8
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  have b56 : ¬ v 56 := u3x0 (d1836 v h) (neg2 b14) (neg2 b50)
  have b70 : ¬ v 70 := u4x2 h.g5.c972 b31 b63 b35
  have b52 : v 52 := u4x0 h.g7.c1299 b63 b55 b56
  have b54 : v 54 := u12x0 (d1961 v h) (neg2 b52) b70 b56 b35 (neg2 b68) b61 b55 b31 b8 (neg2 b50) (neg2 b29)
  have b33 : ¬ v 33 := u4x1 h.g2.c508 (neg2 b29) (neg2 b50) (neg2 b54)
  have b15 : v 15 := u7x1 (d1904 v h) b12 b31 b6 (neg2 b54) (neg2 b50) (neg2 b29)
  have b19 : ¬ v 19 := u4x1 h.g1.c361 (neg2 b15) (neg2 b50) (neg2 b54)
  exact u7x7 (d1908 v h) b19 (neg2 b15) (neg2 b29) b31 b6 b33 (neg2 b50)

theorem d1963 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 52 ∨ v 31 ∨ v 6 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : ¬ v 33 := u4x1 h.g2.c508 (neg2 b29) (neg2 b50) (neg2 b54)
  have b15 : v 15 := u5x0 (d1906 v h) (neg2 b52) (neg2 b54) (neg2 b50) (neg2 b29)
  have b19 : v 19 := u7x0 (d1908 v h) (neg2 b15) (neg2 b29) b31 b6 b33 (neg2 b50)
  exact u4x4 h.g1.c361 (neg2 b15) (neg2 b19) (neg2 b50) (neg2 b54)

theorem d1964 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 63 ∨ v 8 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : ¬ v 6 := u4x0 (d1960 v h) b8 (neg2 b50) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b47 : ¬ v 47 := u3x0 (d1949 v h) (neg2 b50) (neg2 b29)
  have b34 : ¬ v 34 := u6x0 (d1962 v h) b31 b63 b8 (neg2 b50) (neg2 b29)
  have b35 : v 35 := u4x3 h.g5.c975 b31 b63 b34
  have b71 : ¬ v 71 := u4x3 h.g5.c974 b31 b63 b34
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b56 : ¬ v 56 := u4x3 h.g2.c510 (neg2 b29) (neg2 b35) (neg2 b50)
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b52 : v 52 := u4x0 h.g7.c1299 b63 b55 b56
  have b54 : ¬ v 54 := u6x0 (d1963 v h) (neg2 b52) b31 b6 (neg2 b50) (neg2 b29)
  have b51 : v 51 := u4x0 h.g7.c1290 b54 b55 b56
  have b53 : v 53 := u4x0 h.g7.c1344 b54 b55 b56
  have b30 : ¬ v 30 := u4x1 h.g2.c505 (neg2 b29) (neg2 b50) (neg2 b51)
  have b5 : ¬ v 5 := u3x0 (d1796 v h) (neg2 b52) (neg2 b51)
  have b32 : ¬ v 32 := u4x1 h.g2.c507 (neg2 b29) (neg2 b50) (neg2 b53)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b88 : ¬ v 88 := u3x0 h.g7.c1408 (neg2 b70) b31
  have b91 : ¬ v 91 := u3x0 h.g8.c1433 (neg2 b70) b32
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b44 : v 44 := u4x0 h.g6.c1174 b47 b59 b61
  have b46 : ¬ v 46 := u4x1 h.g3.c575 (neg2 b44) (neg2 b51) (neg2 b53)
  have b43 : ¬ v 43 := u4x0 h.g3.c568 (neg2 b44) (neg2 b50) (neg2 b51)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  exact u4x4 (d1645 v h) b43 b47 b77 b62

theorem d1965 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 63 ∨ v 8 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : v 31 := u5x0 (d1964 v h) b63 b8 (neg2 b50) (neg2 b29)
  have b52 : ¬ v 52 := u4x3 h.g2.c506 (neg2 b29) (neg2 b31) (neg2 b50)
  have b6 : ¬ v 6 := u4x0 (d1960 v h) b8 (neg2 b50) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b47 : ¬ v 47 := u3x0 (d1949 v h) (neg2 b50) (neg2 b29)
  have b65 : v 65 := u4x3 h.g7.c1297 b52 b63 b55
  have b56 : v 56 := u4x3 h.g7.c1299 b52 b63 b55
  have b80 : ¬ v 80 := u4x3 h.g7.c1298 b52 b63 b55
  have b14 : ¬ v 14 := u3x1 (d1836 v h) (neg2 b56) (neg2 b50)
  have b35 : ¬ v 35 := u4x1 h.g2.c510 (neg2 b29) (neg2 b50) (neg2 b56)
  have b64 : v 64 := u3x1 (d1857 v h) b14 b6
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b18 : v 18 := u4x0 (d1911 v h) b90 (neg2 b64) (neg2 b65)
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b66 : ¬ v 66 := u6x0 (d1922 v h) (neg2 b56) (neg2 b31) (neg2 b12) (neg2 b50) (neg2 b29)
  have b32 : v 32 := u4x0 h.g5.c1002 b66 b34 b35
  have b53 : ¬ v 53 := u4x3 h.g2.c507 (neg2 b29) (neg2 b32) (neg2 b50)
  have b15 : ¬ v 15 := u4x0 h.g1.c297 (neg2 b18) (neg2 b29) (neg2 b32)
  have b19 : v 19 := u4x1 h.g4.c773 b15 (neg2 b64) (neg2 b65)
  have b33 : ¬ v 33 := u4x3 h.g1.c310 (neg2 b18) (neg2 b19) (neg2 b32)
  have b30 : v 30 := u4x0 h.g5.c960 b33 b59 b35
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b5 : ¬ v 5 := u3x1 (d1778 v h) (neg2 b31) (neg2 b30)
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b88 : ¬ v 88 := u3x0 h.g7.c1411 (neg2 b79) b52
  have b91 : ¬ v 91 := u3x0 h.g8.c1436 (neg2 b79) b53
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b44 : v 44 := u4x0 h.g6.c1174 b47 b59 b61
  have b46 : ¬ v 46 := u4x3 h.g2.c491 (neg2 b30) (neg2 b32) (neg2 b44)
  have b43 : ¬ v 43 := u4x2 h.g2.c484 (neg2 b29) (neg2 b30) (neg2 b44)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  exact u4x4 (d1645 v h) b43 b47 b77 b62

theorem d1966 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 8 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : ¬ v 6 := u4x0 (d1960 v h) b8 (neg2 b50) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b47 : ¬ v 47 := u3x0 (d1949 v h) (neg2 b50) (neg2 b29)
  have b31 : v 31 := u5x0 (d1964 v h) b63 b8 (neg2 b50) (neg2 b29)
  have b52 : ¬ v 52 := u4x3 h.g2.c506 (neg2 b29) (neg2 b31) (neg2 b50)
  have b55 : v 55 := u5x0 (d1965 v h) b63 b8 (neg2 b50) (neg2 b29)
  have b12 : ¬ v 12 := u3x1 (d1835 v h) (neg2 b55) (neg2 b50)
  have b34 : ¬ v 34 := u4x1 h.g2.c509 (neg2 b29) (neg2 b50) (neg2 b55)
  have b14 : v 14 := u3x0 (d1863 v h) b12 b6
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  have b54 : v 54 := u6x3 (d1921 v h) b12 b34 b6 (neg2 b50) (neg2 b29)
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  have b56 : ¬ v 56 := u3x0 (d1836 v h) (neg2 b14) (neg2 b50)
  have b33 : ¬ v 33 := u4x1 h.g2.c508 (neg2 b29) (neg2 b50) (neg2 b54)
  have b79 : ¬ v 79 := u4x2 h.g7.c1296 b52 b63 b56
  have b30 : v 30 := u4x0 h.g5.c966 b33 b34 b35
  have b32 : v 32 := u4x0 h.g5.c1020 b33 b34 b35
  have b66 : ¬ v 66 := u3x0 (d1688 v h) (neg2 b30) (neg2 b29)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b7 : ¬ v 7 := u3x0 (d1779 v h) (neg2 b32) (neg2 b30)
  have b53 : ¬ v 53 := u4x3 h.g2.c507 (neg2 b29) (neg2 b32) (neg2 b50)
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b92 : ¬ v 92 := u3x0 h.g8.c1444 (neg2 b80) b53
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b60 : ¬ v 60 := u3x1 h.g8.c1430 (neg2 b91) b7
  have b44 : v 44 := u4x0 h.g6.c1174 b47 b59 b61
  have b46 : ¬ v 46 := u4x3 h.g2.c491 (neg2 b30) (neg2 b32) (neg2 b44)
  have b43 : ¬ v 43 := u4x2 h.g2.c484 (neg2 b29) (neg2 b30) (neg2 b44)
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  exact u7x7 (d1676 v h) b43 b76 b46 (neg2 b55) b66 (neg2 b54) b60

theorem d1967 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 54 ∨ v 6 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b12 : ¬ v 12 := u3x1 (d1835 v h) (neg2 b55) (neg2 b50)
  have b34 : ¬ v 34 := u4x1 h.g2.c509 (neg2 b29) (neg2 b50) (neg2 b55)
  exact u6x6 (d1921 v h) b12 b34 b6 b54 (neg2 b50) (neg2 b29)

theorem d1968 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 8 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b63 : v 63 := u4x0 (d1966 v h) b8 (neg2 b50) (neg2 b29)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b51 : ¬ v 51 := u4x3 h.g1.c358 (neg2 b15) (neg2 b16) (neg2 b50)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b6 : ¬ v 6 := u4x0 (d1960 v h) b8 (neg2 b50) (neg2 b29)
  have b54 : ¬ v 54 := u6x3 (d1898 v h) (neg2 b15) b6 b52 (neg2 b50) (neg2 b29)
  have b33 : v 33 := u5x0 (d1915 v h) b6 (neg2 b29) b54 (neg2 b50)
  have b19 : ¬ v 19 := u4x1 h.g1.c298 (neg2 b15) (neg2 b29) (neg2 b33)
  have b55 : ¬ v 55 := u5x0 (d1967 v h) b54 b6 (neg2 b50) (neg2 b29)
  have b56 : v 56 := u4x3 h.g7.c1317 b52 b54 b55
  have b61 : v 61 := u4x3 h.g7.c1288 b51 b54 b55
  have b65 : v 65 := u4x3 h.g7.c1315 b52 b54 b55
  have b32 : v 32 := u6x1 (d1955 v h) (neg2 b56) b66 b8 (neg2 b50) (neg2 b29)
  have b64 : v 64 := u3x1 (d1856 v h) (neg2 b61) b6
  have b18 : v 18 := u4x0 h.g4.c827 b19 (neg2 b64) (neg2 b65)
  exact u4x4 h.g1.c297 (neg2 b15) (neg2 b18) (neg2 b29) (neg2 b32)

theorem d1969 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b6 : ¬ v 6 := u4x0 (d1960 v h) b8 (neg2 b50) (neg2 b29)
  have b63 : v 63 := u4x0 (d1966 v h) b8 (neg2 b50) (neg2 b29)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b51 : ¬ v 51 := u4x3 h.g1.c358 (neg2 b15) (neg2 b16) (neg2 b50)
  have b52 : v 52 := u4x0 (d1968 v h) b8 (neg2 b50) (neg2 b29)
  have b31 : ¬ v 31 := u4x1 h.g2.c506 (neg2 b29) (neg2 b50) (neg2 b52)
  have b54 : ¬ v 54 := u6x0 (d1963 v h) (neg2 b52) b31 b6 (neg2 b50) (neg2 b29)
  have b55 : ¬ v 55 := u5x0 (d1967 v h) b54 b6 (neg2 b50) (neg2 b29)
  have b56 : v 56 := u4x3 h.g7.c1290 b51 b54 b55
  have b61 : v 61 := u4x3 h.g7.c1288 b51 b54 b55
  have b21 : ¬ v 21 := u4x1 h.g1.c363 (neg2 b15) (neg2 b50) (neg2 b56)
  have b32 : v 32 := u6x1 (d1955 v h) (neg2 b56) b66 b8 (neg2 b50) (neg2 b29)
  have b64 : v 64 := u3x1 (d1856 v h) (neg2 b61) b6
  have b18 : v 18 := u4x0 h.g4.c819 (neg2 b63) (neg2 b64) b21
  exact u4x4 h.g1.c297 (neg2 b15) (neg2 b18) (neg2 b29) (neg2 b32)

theorem d1970 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ v 55 ∨ v 6 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u3x0 (d1969 v h) (neg2 b50) (neg2 b29)
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b31 : ¬ v 31 := u4x1 h.g2.c506 (neg2 b29) (neg2 b50) (neg2 b52)
  have b54 : ¬ v 54 := u6x0 (d1963 v h) (neg2 b52) b31 b6 (neg2 b50) (neg2 b29)
  have b33 : v 33 := u5x0 (d1915 v h) b6 (neg2 b29) b54 (neg2 b50)
  have b56 : v 56 := u4x3 h.g7.c1344 b53 b54 b55
  have b14 : ¬ v 14 := u3x1 (d1836 v h) (neg2 b56) (neg2 b50)
  have b35 : ¬ v 35 := u4x1 h.g2.c510 (neg2 b29) (neg2 b50) (neg2 b56)
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b63 : v 63 := u4x1 h.g5.c975 b31 b34 b35
  have b66 : v 66 := u8x1 (d1925 v h) (neg2 b56) b31 (neg2 b12) b34 (neg2 b33) (neg2 b50) (neg2 b29)
  exact u2x2 (d1929 v h) (neg2 b63) (neg2 b66)

theorem d1971 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 55 ∨ v 6 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u3x0 (d1969 v h) (neg2 b50) (neg2 b29)
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b33 : v 33 := u5x0 (d1915 v h) b6 (neg2 b29) b54 (neg2 b50)
  have b56 : v 56 := u4x3 h.g7.c1344 b53 b54 b55
  have b14 : ¬ v 14 := u3x1 (d1836 v h) (neg2 b56) (neg2 b50)
  have b35 : ¬ v 35 := u4x1 h.g2.c510 (neg2 b29) (neg2 b50) (neg2 b56)
  have b64 : v 64 := u3x1 (d1857 v h) b14 b6
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b31 : ¬ v 31 := u8x0 (d1923 v h) (neg2 b64) (neg2 b12) b34 (neg2 b33) b54 (neg2 b50) (neg2 b29)
  have b66 : v 66 := u4x1 h.g5.c1002 b32 b34 b35
  have b63 : v 63 := u4x1 h.g5.c975 b31 b34 b35
  exact u2x2 (d1929 v h) (neg2 b63) (neg2 b66)

theorem d1972 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 6 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b8 : v 8 := u3x0 (d1969 v h) (neg2 b50) (neg2 b29)
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b52 : ¬ v 52 := u5x0 (d1970 v h) b55 b6 (neg2 b50) (neg2 b29)
  have b54 : v 54 := u5x0 (d1971 v h) b55 b6 (neg2 b50) (neg2 b29)
  have b33 : ¬ v 33 := u4x1 h.g2.c508 (neg2 b29) (neg2 b50) (neg2 b54)
  have b15 : ¬ v 15 := u6x0 (d1898 v h) b6 b52 (neg2 b54) (neg2 b50) (neg2 b29)
  have b63 : ¬ v 63 := u2x0 (d1873 v h) b15
  have b56 : v 56 := u4x3 h.g7.c1299 b52 b63 b55
  have b12 : ¬ v 12 := u7x0 (d1900 v h) b32 b63 b52 b33 (neg2 b50) (neg2 b29)
  have b14 : ¬ v 14 := u3x1 (d1836 v h) (neg2 b56) (neg2 b50)
  exact u3x3 (d1863 v h) b14 b12 b6

theorem d1973 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b8 : v 8 := u3x0 (d1969 v h) (neg2 b50) (neg2 b29)
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b55 : v 55 := u4x0 (d1972 v h) b6 (neg2 b50) (neg2 b29)
  have b12 : ¬ v 12 := u3x1 (d1835 v h) (neg2 b55) (neg2 b50)
  have b34 : ¬ v 34 := u4x1 h.g2.c509 (neg2 b29) (neg2 b50) (neg2 b55)
  have b54 : v 54 := u5x1 (d1967 v h) (neg2 b55) b6 (neg2 b50) (neg2 b29)
  have b14 : v 14 := u3x0 (d1863 v h) b12 b6
  have b33 : ¬ v 33 := u4x1 h.g2.c508 (neg2 b29) (neg2 b50) (neg2 b54)
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  exact u4x4 h.g5.c1020 b32 b33 b34 b35

theorem d1975 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ v 63 ∨ ¬ v 54 ∨ ¬ v 55 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : ¬ v 34 := u4x1 h.g2.c509 (neg2 b29) (neg2 b50) (neg2 b55)
  have b6 : v 6 := u3x0 (d1973 v h) (neg2 b50) (neg2 b29)
  have b31 : ¬ v 31 := u3x0 (d1814 v h) (neg2 b6) (neg2 b29)
  have b33 : ¬ v 33 := u4x1 h.g2.c508 (neg2 b29) (neg2 b50) (neg2 b54)
  have b65 : v 65 := u4x3 h.g5.c991 b31 b33 b34
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  have b35 : v 35 := u4x3 h.g5.c993 b31 b33 b34
  have b56 : ¬ v 56 := u4x3 h.g2.c510 (neg2 b29) (neg2 b35) (neg2 b50)
  have b64 : v 64 := u4x2 h.g7.c1293 b52 b63 b56
  have b8 : v 8 := u3x0 (d1969 v h) (neg2 b50) (neg2 b29)
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b68 : v 68 := u4x3 h.g5.c1018 b32 b33 b34
  have b66 : ¬ v 66 := u5x0 (d1739 v h) (neg2 b68) (neg2 b55) (neg2 b6) (neg2 b50)
  have b18 : v 18 := u4x0 h.g4.c809 b66 (neg2 b64) (neg2 b65)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b19 : v 19 := u4x1 h.g4.c773 b15 (neg2 b64) (neg2 b65)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b36 : ¬ v 36 := u6x0 (d1741 v h) b66 (neg2 b35) (neg2 b55) (neg2 b50) (neg2 b29)
  have b72 : ¬ v 72 := u2x0 (d1876 v h) b36
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b79 : ¬ v 79 := u4x2 h.g7.c1323 b53 b66 b56
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b89 : ¬ v 89 := u3x0 h.g7.c1419 (neg2 b80) b52
  have b92 : ¬ v 92 := u3x0 h.g8.c1444 (neg2 b80) b53
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b60 : ¬ v 60 := u5x0 (d1724 v h) (neg2 b8) (neg2 b88) (neg2 b6) (neg2 b91)
  have b73 : ¬ v 73 := u5x0 (d1729 v h) (neg2 b8) (neg2 b88) (neg2 b6) (neg2 b91)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b41 : v 41 := u11x0 (d1730 v h) (neg2 b19) (neg2 b35) b73 b60 (neg2 b8) (neg2 b6) (neg2 b18) b63 (neg2 b30) (neg2 b29)
  have b40 : v 40 := u4x1 h.g5.c1040 b36 b60 (neg2 b74)
  exact u4x4 h.g3.c565 (neg2 b40) (neg2 b41) (neg2 b54) (neg2 b55)

theorem d1976 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 63 ∨ ¬ v 35 ∨ ¬ v 55 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u3x0 (d1973 v h) (neg2 b50) (neg2 b29)
  have b45 : ¬ v 45 := u3x0 (d1826 v h) (neg2 b43) (neg2 b6)
  exact u7x7 (d1943 v h) (neg2 b43) b45 b63 (neg2 b55) (neg2 b35) (neg2 b50) (neg2 b29)

theorem d1977 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 54 ∨ ¬ v 55 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u3x0 (d1973 v h) (neg2 b50) (neg2 b29)
  have b8 : v 8 := u3x0 (d1969 v h) (neg2 b50) (neg2 b29)
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b34 : ¬ v 34 := u4x1 h.g2.c509 (neg2 b29) (neg2 b50) (neg2 b55)
  have b33 : ¬ v 33 := u4x1 h.g2.c508 (neg2 b29) (neg2 b50) (neg2 b54)
  have b68 : v 68 := u4x3 h.g5.c1018 b32 b33 b34
  have b66 : ¬ v 66 := u5x0 (d1739 v h) (neg2 b68) (neg2 b55) (neg2 b6) (neg2 b50)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b31 : ¬ v 31 := u3x0 (d1814 v h) (neg2 b6) (neg2 b29)
  have b35 : v 35 := u4x3 h.g5.c993 b31 b33 b34
  have b56 : ¬ v 56 := u4x3 h.g2.c510 (neg2 b29) (neg2 b35) (neg2 b50)
  have b79 : ¬ v 79 := u4x2 h.g7.c1323 b53 b66 b56
  have b71 : ¬ v 71 := u4x3 h.g5.c1019 b32 b33 b34
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  have b47 : ¬ v 47 := u3x0 (d1949 v h) (neg2 b50) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b30 : ¬ v 30 := u6x0 (d1975 v h) b63 (neg2 b54) (neg2 b55) (neg2 b50) (neg2 b29)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b88 : ¬ v 88 := u3x0 h.g7.c1408 (neg2 b70) b31
  have b91 : ¬ v 91 := u3x0 h.g8.c1433 (neg2 b70) b32
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b80 : ¬ v 80 := u3x1 h.g7.c1419 (neg2 b89) b52
  have b78 : v 78 := u3x0 h.g8.c1448 b79 b80
  have b51 : v 51 := u2x1 (d1884 v h) (neg2 b78)
  have b11 : ¬ v 11 := u3x1 (d1799 v h) (neg2 b51) (neg2 b55)
  have b62 : ¬ v 62 := u4x0 (d1740 v h) b11 (neg2 b8) (neg2 b6)
  have b43 : ¬ v 43 := u6x0 (d1976 v h) b63 (neg2 b35) (neg2 b55) (neg2 b50) (neg2 b29)
  have b77 : v 77 := u4x2 (d1645 v h) b43 b47 b62
  have b46 : v 46 := u3x2 h.g8.c1443 (neg2 b92) (neg2 b77)
  have b45 : v 45 := u3x2 h.g7.c1418 (neg2 b89) (neg2 b77)
  exact u4x4 h.g1.c243 (neg2 b6) (neg2 b8) (neg2 b45) (neg2 b46)

theorem d1978 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 55 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b34 : ¬ v 34 := u4x1 h.g2.c509 (neg2 b29) (neg2 b50) (neg2 b55)
  have b6 : v 6 := u3x0 (d1973 v h) (neg2 b50) (neg2 b29)
  have b31 : ¬ v 31 := u3x0 (d1814 v h) (neg2 b6) (neg2 b29)
  have b8 : v 8 := u3x0 (d1969 v h) (neg2 b50) (neg2 b29)
  have b33 : ¬ v 33 := u4x1 h.g2.c508 (neg2 b29) (neg2 b50) (neg2 b54)
  have b65 : v 65 := u4x3 h.g5.c991 b31 b33 b34
  have b63 : v 63 := u5x0 (d1977 v h) (neg2 b54) (neg2 b55) (neg2 b50) (neg2 b29)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b20 : ¬ v 20 := u4x1 h.g1.c362 (neg2 b15) (neg2 b50) (neg2 b55)
  exact u4x4 h.g4.c821 b18 (neg2 b63) b20 (neg2 b65)

theorem d1979 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 55 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b34 : ¬ v 34 := u4x1 h.g2.c509 (neg2 b29) (neg2 b50) (neg2 b55)
  have b8 : v 8 := u3x0 (d1969 v h) (neg2 b50) (neg2 b29)
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b20 : ¬ v 20 := u4x1 h.g1.c362 (neg2 b15) (neg2 b50) (neg2 b55)
  have b35 : v 35 := u4x3 h.g5.c1002 b32 b66 b34
  have b21 : v 21 := u4x3 h.g4.c822 b18 (neg2 b63) b20
  exact u4x4 h.g1.c300 (neg2 b15) (neg2 b21) (neg2 b29) (neg2 b35)

theorem d1980 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 67 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x1 (d1808 v h) (neg2 b22) (neg2 b6)
  have b28 : ¬ v 28 := u4x1 h.g1.c384 (neg2 b22) (neg2 b29) (neg2 b35)
  exact u4x4 h.g5.c900 b24 (neg2 b66) (neg2 b67) b28

theorem d1984 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 90 ∨ v 43 ∨ v 87 ∨ v 52 ∨ ¬ v 6 ∨ v 53 ∨ ¬ v 8 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b89 : ¬ v 89 := u3x0 h.g7.c1419 (neg2 b80) b52
  have b92 : ¬ v 92 := u3x0 h.g8.c1444 (neg2 b80) b53
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b60 : ¬ v 60 := u5x0 (d1724 v h) (neg2 b8) (neg2 b88) (neg2 b6) (neg2 b91)
  have b77 : ¬ v 77 := u4x3 h.g6.c1148 b43 b47 b60
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b45 : v 45 := u3x2 h.g7.c1410 (neg2 b88) (neg2 b76)
  exact u4x4 h.g1.c243 (neg2 b6) (neg2 b8) (neg2 b45) (neg2 b46)

theorem d1985 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b6 : v 6 := u3x0 (d1973 v h) (neg2 b50) (neg2 b29)
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  have b31 : ¬ v 31 := u3x0 (d1814 v h) (neg2 b6) (neg2 b29)
  have b8 : v 8 := u3x0 (d1969 v h) (neg2 b50) (neg2 b29)
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b47 : ¬ v 47 := u3x0 (d1949 v h) (neg2 b50) (neg2 b29)
  have b34 : ¬ v 34 := u4x1 h.g2.c509 (neg2 b29) (neg2 b50) (neg2 b55)
  have b54 : ¬ v 54 := u4x0 (d1978 v h) (neg2 b55) (neg2 b50) (neg2 b29)
  have b63 : ¬ v 63 := u4x0 (d1979 v h) (neg2 b55) (neg2 b50) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b35 : v 35 := u4x3 h.g5.c975 b31 b63 b34
  have b71 : ¬ v 71 := u4x3 h.g5.c974 b31 b63 b34
  have b43 : ¬ v 43 := u6x0 (d1976 v h) b63 (neg2 b35) (neg2 b55) (neg2 b50) (neg2 b29)
  have b56 : ¬ v 56 := u4x3 h.g2.c510 (neg2 b29) (neg2 b35) (neg2 b50)
  have b79 : ¬ v 79 := u4x2 h.g7.c1314 b52 b54 b56
  have b67 : v 67 := u4x2 h.g7.c1338 b53 b54 b56
  have b66 : ¬ v 66 := u5x0 (d1980 v h) (neg2 b67) (neg2 b35) (neg2 b6) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b80 : ¬ v 80 := u9x0 (d1984 v h) b90 b43 b87 b52 (neg2 b6) b53 (neg2 b8) b47
  have b78 : v 78 := u3x0 h.g8.c1448 b79 b80
  have b51 : v 51 := u2x1 (d1884 v h) (neg2 b78)
  have b30 : ¬ v 30 := u3x1 (d1732 v h) (neg2 b78) (neg2 b29)
  have b11 : ¬ v 11 := u3x1 (d1799 v h) (neg2 b51) (neg2 b55)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b62 : ¬ v 62 := u4x0 (d1740 v h) b11 (neg2 b8) (neg2 b6)
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b77 : v 77 := u4x2 (d1645 v h) b43 b47 b62
  have b88 : ¬ v 88 := u3x0 h.g7.c1408 (neg2 b70) b31
  have b91 : ¬ v 91 := u3x0 h.g8.c1433 (neg2 b70) b32
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b45 : v 45 := u3x2 h.g7.c1418 (neg2 b89) (neg2 b77)
  have b46 : v 46 := u3x2 h.g8.c1443 (neg2 b92) (neg2 b77)
  exact u4x4 h.g1.c243 (neg2 b6) (neg2 b8) (neg2 b45) (neg2 b46)

theorem d1986 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 43 ∨ v 66 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u3x0 (d1969 v h) (neg2 b50) (neg2 b29)
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b55 : ¬ v 55 := u3x0 (d1985 v h) (neg2 b50) (neg2 b29)
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b56 : v 56 := u4x3 h.g7.c1326 b53 b66 b55
  have b35 : ¬ v 35 := u4x1 h.g2.c510 (neg2 b29) (neg2 b50) (neg2 b56)
  have b70 : ¬ v 70 := u4x2 h.g5.c999 b32 b66 b35
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  have b80 : ¬ v 80 := u4x3 h.g7.c1325 b53 b66 b55
  have b6 : v 6 := u3x0 (d1973 v h) (neg2 b50) (neg2 b29)
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  have b31 : ¬ v 31 := u3x0 (d1814 v h) (neg2 b6) (neg2 b29)
  have b47 : ¬ v 47 := u3x0 (d1949 v h) (neg2 b50) (neg2 b29)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b87 : ¬ v 87 := u3x0 h.g7.c1400 (neg2 b69) b31
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b11 : ¬ v 11 := u3x0 (d1781 v h) (neg2 b30) (neg2 b34)
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b62 : ¬ v 62 := u4x0 (d1740 v h) b11 (neg2 b8) (neg2 b6)
  have b88 : ¬ v 88 := u3x0 h.g7.c1411 (neg2 b79) b52
  have b77 : v 77 := u4x2 (d1645 v h) b43 b47 b62
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b46 : v 46 := u3x2 h.g8.c1443 (neg2 b92) (neg2 b77)
  have b45 : v 45 := u3x2 h.g7.c1418 (neg2 b89) (neg2 b77)
  exact u4x4 h.g1.c243 (neg2 b6) (neg2 b8) (neg2 b45) (neg2 b46)

theorem d1987 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 66 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b8 : v 8 := u3x0 (d1969 v h) (neg2 b50) (neg2 b29)
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b55 : ¬ v 55 := u3x0 (d1985 v h) (neg2 b50) (neg2 b29)
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b56 : v 56 := u4x3 h.g7.c1326 b53 b66 b55
  have b35 : ¬ v 35 := u4x1 h.g2.c510 (neg2 b29) (neg2 b50) (neg2 b56)
  have b70 : ¬ v 70 := u4x2 h.g5.c999 b32 b66 b35
  have b80 : ¬ v 80 := u4x3 h.g7.c1325 b53 b66 b55
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b6 : v 6 := u3x0 (d1973 v h) (neg2 b50) (neg2 b29)
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  have b31 : ¬ v 31 := u3x0 (d1814 v h) (neg2 b6) (neg2 b29)
  have b47 : ¬ v 47 := u3x0 (d1949 v h) (neg2 b50) (neg2 b29)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b92 : ¬ v 92 := u5x0 (d1986 v h) b43 b66 (neg2 b50) (neg2 b29)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b79 : ¬ v 79 := u3x1 h.g8.c1436 (neg2 b91) b53
  have b78 : v 78 := u3x0 h.g8.c1448 b79 b80
  have b87 : ¬ v 87 := u3x0 h.g7.c1403 (neg2 b78) b52
  have b30 : ¬ v 30 := u3x1 (d1732 v h) (neg2 b78) (neg2 b29)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b89 : ¬ v 89 := u3x0 h.g7.c1416 (neg2 b71) b31
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b60 : ¬ v 60 := u5x0 (d1724 v h) (neg2 b8) (neg2 b88) (neg2 b6) (neg2 b91)
  have b77 : ¬ v 77 := u4x3 h.g6.c1148 b43 b47 b60
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b45 : v 45 := u3x2 h.g7.c1410 (neg2 b88) (neg2 b76)
  exact u4x4 h.g1.c243 (neg2 b6) (neg2 b8) (neg2 b45) (neg2 b46)

theorem d1988 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b55 : ¬ v 55 := u3x0 (d1985 v h) (neg2 b50) (neg2 b29)
  have b8 : v 8 := u3x0 (d1969 v h) (neg2 b50) (neg2 b29)
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b47 : ¬ v 47 := u3x0 (d1949 v h) (neg2 b50) (neg2 b29)
  have b56 : v 56 := u4x3 h.g7.c1326 b53 b66 b55
  have b35 : ¬ v 35 := u4x1 h.g2.c510 (neg2 b29) (neg2 b50) (neg2 b56)
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  have b43 : v 43 := u4x0 (d1987 v h) b66 (neg2 b50) (neg2 b29)
  have b46 : ¬ v 46 := u3x1 (d1827 v h) (neg2 b43) (neg2 b8)
  have b49 : ¬ v 49 := u4x1 h.g3.c573 (neg2 b43) (neg2 b50) (neg2 b56)
  have b48 : ¬ v 48 := u4x3 h.g2.c488 (neg2 b29) (neg2 b34) (neg2 b43)
  exact u4x4 h.g6.c1236 b46 b47 b48 b49

theorem d1989 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b6 : v 6 := u3x0 (d1973 v h) (neg2 b50) (neg2 b29)
  have b31 : ¬ v 31 := u3x0 (d1814 v h) (neg2 b6) (neg2 b29)
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  have b55 : ¬ v 55 := u3x0 (d1985 v h) (neg2 b50) (neg2 b29)
  have b66 : v 66 := u3x0 (d1988 v h) (neg2 b50) (neg2 b29)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b63 : ¬ v 63 := u2x0 (d1929 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x1 (d1808 v h) (neg2 b22) (neg2 b6)
  have b56 : v 56 := u4x3 h.g7.c1299 b52 b63 b55
  have b35 : ¬ v 35 := u4x1 h.g2.c510 (neg2 b29) (neg2 b50) (neg2 b56)
  have b28 : ¬ v 28 := u4x1 h.g2.c447 (neg2 b22) (neg2 b50) (neg2 b56)
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b27 : v 27 := u4x2 h.g5.c903 b24 (neg2 b66) b28
  exact u4x4 h.g1.c383 (neg2 b22) (neg2 b27) (neg2 b29) (neg2 b34)

theorem d1990 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ ¬ v 88 ∨ v 55 ∨ v 63 ∨ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b80 : ¬ v 80 := u4x3 h.g7.c1298 b52 b63 b55
  have b79 : ¬ v 79 := u3x1 h.g7.c1411 (neg2 b88) b52
  exact u3x3 h.g8.c1448 b78 b79 b80

theorem d1991 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 11 ∨ v 67 ∨ ¬ v 88 ∨ ¬ v 8 ∨ v 68 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u3x2 (d1846 v h) b67 b68
  have b46 : v 46 := u4x0 h.g6.c1228 b47 b67 b68
  have b45 : ¬ v 45 := u4x2 h.g1.c243 (neg2 b6) (neg2 b8) (neg2 b46)
  have b43 : ¬ v 43 := u3x0 (d1827 v h) (neg2 b46) (neg2 b8)
  have b48 : ¬ v 48 := u4x3 h.g0.c122 (neg2 b7) (neg2 b11) (neg2 b46)
  have b77 : ¬ v 77 := u4x3 h.g6.c1208 b45 b47 b48
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d1992 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 56 ∨ v 55 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 66 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b27 : ¬ v 27 := u4x1 h.g1.c383 (neg2 b22) (neg2 b29) (neg2 b34)
  have b12 : ¬ v 12 := u3x1 (d1817 v h) (neg2 b34) (neg2 b29)
  have b63 : ¬ v 63 := u2x0 (d1929 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b30 : ¬ v 30 := u3x1 (d1688 v h) (neg2 b66) (neg2 b29)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b31 : ¬ v 31 := u3x0 (d1814 v h) (neg2 b6) (neg2 b29)
  have b24 : ¬ v 24 := u3x1 (d1808 v h) (neg2 b22) (neg2 b6)
  have b70 : ¬ v 70 := u4x2 h.g5.c972 b31 b63 b35
  have b68 : ¬ v 68 := u4x3 h.g5.c902 b24 (neg2 b66) b27
  have b28 : v 28 := u4x3 h.g4.c894 b24 b63 b27
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b8 : v 8 := u3x2 (d1870 v h) b68 b12
  have b13 : ¬ v 13 := u3x1 (d1776 v h) (neg2 b28) (neg2 b23)
  have b89 : ¬ v 89 := u3x0 h.g7.c1416 (neg2 b71) b31
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b67 : ¬ v 67 := u3x1 h.g7.c1407 (neg2 b88) b24
  have b33 : v 33 := u4x1 h.g5.c1012 b32 b67 b68
  have b7 : v 7 := u3x2 (d1846 v h) b67 b68
  have b5 : ¬ v 5 := u4x0 h.g0.c12 (neg2 b7) (neg2 b6) (neg2 b8)
  have b11 : v 11 := u3x1 (d1845 v h) b5 b13
  have b52 : v 52 := u5x0 (d1990 v h) (neg2 b88) b55 b63 b78
  have b53 : ¬ v 53 := u4x3 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b52)
  have b54 : v 54 := u4x1 h.g7.c1342 b53 b55 b68
  have b47 : v 47 := u7x0 (d1991 v h) (neg2 b11) b67 (neg2 b88) (neg2 b8) b68 (neg2 b6)
  have b48 : ¬ v 48 := u4x3 h.g2.c502 (neg2 b33) (neg2 b34) (neg2 b47)
  have b45 : ¬ v 45 := u4x0 h.g3.c580 (neg2 b47) (neg2 b52) (neg2 b54)
  have b49 : ¬ v 49 := u4x1 h.g3.c587 (neg2 b47) (neg2 b54) (neg2 b56)
  exact u4x4 h.g6.c1191 b45 b63 b48 b49

theorem d1993 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 54 ∨ ¬ v 52 ∨ ¬ v 33 ∨ ¬ v 56 ∨ ¬ v 34 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b48 : ¬ v 48 := u4x3 h.g2.c502 (neg2 b33) (neg2 b34) (neg2 b47)
  have b45 : ¬ v 45 := u4x0 h.g3.c580 (neg2 b47) (neg2 b52) (neg2 b54)
  have b49 : ¬ v 49 := u4x1 h.g3.c587 (neg2 b47) (neg2 b54) (neg2 b56)
  exact u4x4 h.g6.c1191 b45 b63 b48 b49

theorem d1994 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 55 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 66 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b27 : ¬ v 27 := u4x1 h.g1.c383 (neg2 b22) (neg2 b29) (neg2 b34)
  have b12 : ¬ v 12 := u3x1 (d1817 v h) (neg2 b34) (neg2 b29)
  have b63 : ¬ v 63 := u2x0 (d1929 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b30 : ¬ v 30 := u3x1 (d1688 v h) (neg2 b66) (neg2 b29)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b6 : ¬ v 6 := u7x0 (d1992 v h) (neg2 b56) b55 b35 (neg2 b34) (neg2 b66) (neg2 b29)
  have b14 : v 14 := u4x3 h.g4.c705 b6 b63 b12
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  have b28 : ¬ v 28 := u3x0 (d1812 v h) (neg2 b14) (neg2 b22)
  have b24 : v 24 := u4x0 h.g5.c903 (neg2 b66) b27 b28
  have b31 : ¬ v 31 := u4x3 h.g1.c380 (neg2 b22) (neg2 b24) (neg2 b29)
  have b5 : ¬ v 5 := u3x1 (d1772 v h) (neg2 b23) (neg2 b24)
  have b70 : ¬ v 70 := u4x2 h.g5.c972 b31 b63 b35
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b33 : v 33 := u6x5 (d1903 v h) b30 b70 b61 b31 b6
  have b89 : ¬ v 89 := u3x0 h.g7.c1416 (neg2 b71) b31
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b52 : v 52 := u5x0 (d1990 v h) (neg2 b88) b55 b63 b78
  have b60 : ¬ v 60 := u3x1 h.g7.c1405 (neg2 b88) b5
  have b51 : ¬ v 51 := u4x2 h.g2.c448 (neg2 b23) (neg2 b24) (neg2 b52)
  have b54 : v 54 := u4x1 h.g7.c1288 b51 b55 b61
  have b47 : ¬ v 47 := u7x0 (d1993 v h) (neg2 b54) (neg2 b52) (neg2 b33) (neg2 b56) (neg2 b34) b63
  have b44 : v 44 := u4x0 h.g6.c1174 b47 b59 b61
  have b45 : ¬ v 45 := u4x3 h.g2.c427 (neg2 b23) (neg2 b24) (neg2 b44)
  have b43 : ¬ v 43 := u4x2 h.g2.c421 (neg2 b22) (neg2 b23) (neg2 b44)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b77 : ¬ v 77 := u4x3 h.g6.c1148 b43 b47 b60
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d1995 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 24 ∨ v 59 ∨ v 61 ∨ ¬ v 88 ∨ ¬ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b5 : ¬ v 5 := u3x1 (d1772 v h) (neg2 b23) (neg2 b24)
  have b60 : ¬ v 60 := u3x1 h.g7.c1405 (neg2 b88) b5
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b44 : v 44 := u4x0 h.g6.c1174 b47 b59 b61
  have b45 : ¬ v 45 := u4x3 h.g2.c427 (neg2 b23) (neg2 b24) (neg2 b44)
  have b43 : ¬ v 43 := u4x2 h.g2.c421 (neg2 b22) (neg2 b23) (neg2 b44)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b77 : ¬ v 77 := u4x3 h.g6.c1148 b43 b47 b60
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d1996 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 88 ∨ v 55 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 66 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : ¬ v 63 := u2x0 (d1929 v h) (neg2 b66)
  have b56 : ¬ v 56 := u6x0 (d1994 v h) b55 b35 (neg2 b34) (neg2 b66) (neg2 b29)
  have b52 : v 52 := u4x0 h.g7.c1299 b63 b55 b56
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b54 : v 54 := u4x1 h.g6.c1263 b50 b55 b56
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b27 : ¬ v 27 := u4x1 h.g1.c383 (neg2 b22) (neg2 b29) (neg2 b34)
  have b12 : ¬ v 12 := u3x1 (d1817 v h) (neg2 b34) (neg2 b29)
  have b30 : ¬ v 30 := u3x1 (d1688 v h) (neg2 b66) (neg2 b29)
  have b14 : v 14 := u4x3 h.g4.c705 b6 b63 b12
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b28 : ¬ v 28 := u3x0 (d1812 v h) (neg2 b14) (neg2 b22)
  have b33 : v 33 := u4x1 h.g5.c960 b30 b59 b35
  have b24 : v 24 := u4x0 h.g5.c903 (neg2 b66) b27 b28
  have b47 : v 47 := u6x0 (d1995 v h) (neg2 b24) b59 b61 (neg2 b88) (neg2 b66)
  have b48 : ¬ v 48 := u4x3 h.g2.c502 (neg2 b33) (neg2 b34) (neg2 b47)
  have b43 : ¬ v 43 := u4x2 h.g2.c487 (neg2 b29) (neg2 b33) (neg2 b47)
  have b45 : ¬ v 45 := u4x0 h.g3.c580 (neg2 b47) (neg2 b52) (neg2 b54)
  have b77 : ¬ v 77 := u4x3 h.g6.c1190 b45 b63 b48
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d1997 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 55 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 66 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b63 : ¬ v 63 := u2x0 (d1929 v h) (neg2 b66)
  have b56 : ¬ v 56 := u6x0 (d1994 v h) b55 b35 (neg2 b34) (neg2 b66) (neg2 b29)
  have b52 : v 52 := u4x0 h.g7.c1299 b63 b55 b56
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b54 : v 54 := u4x1 h.g6.c1263 b50 b55 b56
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b27 : ¬ v 27 := u4x1 h.g1.c383 (neg2 b22) (neg2 b29) (neg2 b34)
  have b12 : ¬ v 12 := u3x1 (d1817 v h) (neg2 b34) (neg2 b29)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b6 : v 6 := u7x0 (d1996 v h) (neg2 b88) b55 b35 (neg2 b34) (neg2 b66) (neg2 b29)
  have b24 : ¬ v 24 := u3x1 (d1808 v h) (neg2 b22) (neg2 b6)
  have b68 : ¬ v 68 := u4x3 h.g5.c902 b24 (neg2 b66) b27
  have b28 : v 28 := u4x3 h.g4.c894 b24 b63 b27
  have b67 : ¬ v 67 := u3x1 h.g7.c1407 (neg2 b88) b24
  have b8 : v 8 := u3x2 (d1870 v h) b68 b12
  have b13 : ¬ v 13 := u3x1 (d1776 v h) (neg2 b28) (neg2 b23)
  have b7 : v 7 := u3x2 (d1846 v h) b67 b68
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b5 : ¬ v 5 := u4x0 h.g0.c12 (neg2 b7) (neg2 b6) (neg2 b8)
  have b33 : v 33 := u4x1 h.g5.c1012 b32 b67 b68
  have b11 : v 11 := u3x1 (d1845 v h) b5 b13
  have b47 : v 47 := u7x0 (d1991 v h) (neg2 b11) b67 (neg2 b88) (neg2 b8) b68 (neg2 b6)
  have b48 : ¬ v 48 := u4x3 h.g2.c502 (neg2 b33) (neg2 b34) (neg2 b47)
  have b43 : ¬ v 43 := u4x2 h.g2.c487 (neg2 b29) (neg2 b33) (neg2 b47)
  have b45 : ¬ v 45 := u4x0 h.g3.c580 (neg2 b47) (neg2 b52) (neg2 b54)
  have b77 : ¬ v 77 := u4x3 h.g6.c1190 b45 b63 b48
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d1998 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 89 ∨ v 35 ∨ v 69 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b70 : ¬ v 70 := u4x2 h.g5.c972 b31 b63 b35
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d1999 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 34 ∨ ¬ v 66 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b27 : ¬ v 27 := u4x1 h.g1.c383 (neg2 b22) (neg2 b29) (neg2 b34)
  have b12 : ¬ v 12 := u3x1 (d1817 v h) (neg2 b34) (neg2 b29)
  have b63 : ¬ v 63 := u2x0 (d1929 v h) (neg2 b66)
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b24 : ¬ v 24 := u4x1 h.g1.c380 (neg2 b22) (neg2 b29) (neg2 b31)
  have b14 : v 14 := u4x3 h.g4.c705 b6 b63 b12
  have b28 : v 28 := u4x3 h.g4.c894 b24 b63 b27
  exact u3x3 (d1812 v h) (neg2 b28) (neg2 b14) (neg2 b22)

theorem d2000 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 55 ∨ ¬ v 88 ∨ v 70 ∨ v 31 ∨ v 27 ∨ v 12 ∨ ¬ v 34 ∨ v 30 ∨ ¬ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b63 : ¬ v 63 := u2x0 (d1929 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b14 : v 14 := u4x3 h.g4.c705 b6 b63 b12
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b28 : ¬ v 28 := u3x0 (d1812 v h) (neg2 b14) (neg2 b22)
  have b33 : v 33 := u6x5 (d1903 v h) b30 b70 b61 b31 b6
  have b24 : v 24 := u4x0 h.g5.c903 (neg2 b66) b27 b28
  have b54 : ¬ v 54 := u4x2 h.g3.c523 (neg2 b33) (neg2 b34) (neg2 b55)
  have b5 : ¬ v 5 := u3x1 (d1772 v h) (neg2 b23) (neg2 b24)
  have b51 : v 51 := u4x0 h.g6.c1282 b54 b59 b61
  have b60 : ¬ v 60 := u3x1 h.g7.c1405 (neg2 b88) b5
  have b11 : ¬ v 11 := u3x1 (d1799 v h) (neg2 b51) (neg2 b55)
  have b62 : v 62 := u6x4 (d1456 v h) b54 b59 b60 b61 (neg2 b66)
  exact u3x3 (d1844 v h) (neg2 b62) b5 b11

theorem d2001 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 34 ∨ ¬ v 66 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b31 : ¬ v 31 := u4x0 (d1999 v h) (neg2 b34) (neg2 b66) (neg2 b29)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b27 : ¬ v 27 := u4x1 h.g1.c383 (neg2 b22) (neg2 b29) (neg2 b34)
  have b12 : ¬ v 12 := u3x1 (d1817 v h) (neg2 b34) (neg2 b29)
  have b63 : ¬ v 63 := u2x0 (d1929 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b30 : ¬ v 30 := u3x1 (d1688 v h) (neg2 b66) (neg2 b29)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b70 : ¬ v 70 := u4x2 h.g5.c972 b31 b63 b35
  have b89 : ¬ v 89 := u5x1 (d1998 v h) b31 b35 b69 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b55 : v 55 := u6x1 (d1997 v h) (neg2 b88) b35 (neg2 b34) (neg2 b66) (neg2 b29)
  have b6 : v 6 := u10x0 (d2000 v h) (neg2 b55) (neg2 b88) b70 b31 b27 b12 (neg2 b34) b30 (neg2 b66)
  have b24 : ¬ v 24 := u3x1 (d1808 v h) (neg2 b22) (neg2 b6)
  have b68 : ¬ v 68 := u4x3 h.g5.c902 b24 (neg2 b66) b27
  have b28 : v 28 := u4x3 h.g4.c894 b24 b63 b27
  have b67 : ¬ v 67 := u3x1 h.g7.c1407 (neg2 b88) b24
  have b8 : v 8 := u3x2 (d1870 v h) b68 b12
  have b13 : ¬ v 13 := u3x1 (d1776 v h) (neg2 b28) (neg2 b23)
  have b7 : v 7 := u3x2 (d1846 v h) b67 b68
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b5 : ¬ v 5 := u4x0 h.g0.c12 (neg2 b7) (neg2 b6) (neg2 b8)
  have b33 : v 33 := u4x1 h.g5.c1012 b32 b67 b68
  have b11 : v 11 := u3x1 (d1845 v h) b5 b13
  have b54 : ¬ v 54 := u4x2 h.g3.c523 (neg2 b33) (neg2 b34) (neg2 b55)
  have b53 : ¬ v 53 := u4x2 h.g0.c143 (neg2 b7) (neg2 b11) (neg2 b55)
  exact u4x4 h.g7.c1336 b53 b54 b67 b68

theorem d2002 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 66 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b12 : ¬ v 12 := u3x1 (d1817 v h) (neg2 b34) (neg2 b29)
  have b27 : ¬ v 27 := u4x1 h.g1.c383 (neg2 b22) (neg2 b29) (neg2 b34)
  have b35 : v 35 := u4x0 (d2001 v h) (neg2 b34) (neg2 b66) (neg2 b29)
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b28 : ¬ v 28 := u4x1 h.g1.c384 (neg2 b22) (neg2 b29) (neg2 b35)
  have b6 : v 6 := u3x2 (d1863 v h) b14 b12
  have b24 : v 24 := u4x0 h.g5.c903 (neg2 b66) b27 b28
  exact u3x3 (d1808 v h) (neg2 b22) (neg2 b24) (neg2 b6)

theorem d2003 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 51 ∨ v 5 ∨ v 68 ∨ v 62 ∨ ¬ v 8 ∨ v 67 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u3x2 (d1846 v h) b67 b68
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b53 : v 53 := u4x0 h.g7.c1336 b54 b67 b68
  have b60 : v 60 := u4x2 h.g6.c1255 b50 b54 b62
  have b59 : v 59 := u5x4 (d1702 v h) b54 b51 b50 b62
  exact u8x8 (d1481 v h) b5 b54 (neg2 b8) (neg2 b59) (neg2 b60) (neg2 b7) b78 (neg2 b53)

theorem d2004 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 56 ∨ ¬ v 89 ∨ v 63 ∨ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b80 : ¬ v 80 := u3x1 h.g7.c1419 (neg2 b89) b52
  have b79 : ¬ v 79 := u4x2 h.g7.c1296 b52 b63 b56
  exact u3x3 h.g8.c1448 b78 b79 b80

theorem d2006 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 68 ∨ v 62 ∨ ¬ v 89 ∨ ¬ v 8 ∨ v 67 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b46 : v 46 := u4x0 h.g6.c1228 b47 b67 b68
  have b45 : ¬ v 45 := u4x2 h.g1.c243 (neg2 b6) (neg2 b8) (neg2 b46)
  have b43 : ¬ v 43 := u3x0 (d1827 v h) (neg2 b46) (neg2 b8)
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  exact u4x4 (d1645 v h) b43 b47 b77 b62

theorem d2007 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 75 ∨ v 49 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b76 : ¬ v 76 := u4x2 h.g6.c1188 b45 b63 b49
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d2008 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 33 ∨ ¬ v 89 ∨ ¬ v 35 ∨ v 63 ∨ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b56 : ¬ v 56 := u4x3 h.g3.c524 (neg2 b33) (neg2 b35) (neg2 b54)
  have b52 : ¬ v 52 := u4x2 h.g3.c580 (neg2 b45) (neg2 b47) (neg2 b54)
  exact u5x5 (d2004 v h) b52 b56 (neg2 b89) b63 b78

theorem d2009 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 66 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b34 : ¬ v 34 := u3x0 (d2002 v h) (neg2 b66) (neg2 b29)
  have b63 : ¬ v 63 := u2x0 (d1929 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b30 : ¬ v 30 := u3x1 (d1688 v h) (neg2 b66) (neg2 b29)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b31 : ¬ v 31 := u3x0 (d1814 v h) (neg2 b6) (neg2 b29)
  have b24 : ¬ v 24 := u3x1 (d1808 v h) (neg2 b22) (neg2 b6)
  have b35 : v 35 := u4x3 h.g5.c975 b31 b63 b34
  have b71 : ¬ v 71 := u4x3 h.g5.c974 b31 b63 b34
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b28 : ¬ v 28 := u4x1 h.g1.c384 (neg2 b22) (neg2 b29) (neg2 b35)
  have b67 : ¬ v 67 := u5x1 (d1980 v h) (neg2 b66) (neg2 b35) (neg2 b6) (neg2 b29)
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b27 : v 27 := u4x2 h.g5.c903 b24 (neg2 b66) b28
  have b8 : v 8 := u3x2 (d1866 v h) b67 b14
  have b88 : ¬ v 88 := u3x0 h.g7.c1408 (neg2 b70) b31
  have b11 : ¬ v 11 := u3x1 (d1775 v h) (neg2 b27) (neg2 b23)
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b62 : ¬ v 62 := u4x0 (d1740 v h) b11 (neg2 b8) (neg2 b6)
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b33 : v 33 := u4x1 h.g5.c1018 b32 b34 b68
  have b7 : v 7 := u3x2 (d1846 v h) b67 b68
  have b5 : ¬ v 5 := u4x0 h.g0.c12 (neg2 b7) (neg2 b6) (neg2 b8)
  have b47 : v 47 := u7x0 (d2006 v h) b68 b62 (neg2 b89) (neg2 b8) b67 (neg2 b6)
  have b43 : ¬ v 43 := u4x2 h.g2.c487 (neg2 b29) (neg2 b33) (neg2 b47)
  have b49 : ¬ v 49 := u4x3 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b47)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  have b54 : ¬ v 54 := u8x0 (d2008 v h) (neg2 b45) (neg2 b47) (neg2 b33) (neg2 b89) (neg2 b35) b63 b78
  have b55 : v 55 := u4x2 h.g6.c1261 b50 b54 b62
  have b51 : v 51 := u8x1 (d2003 v h) b54 b5 b68 b62 (neg2 b8) b67 b50
  exact u4x4 h.g2.c451 (neg2 b23) (neg2 b27) (neg2 b51) (neg2 b55)

theorem d2010 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 61 ∨ ¬ v 89 ∨ ¬ v 24 ∨ v 59 ∨ ¬ v 23 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u3x1 (d1772 v h) (neg2 b23) (neg2 b24)
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b80 : v 80 := u4x2 (d1595 v h) b50 b62 b54
  have b51 : v 51 := u4x0 h.g6.c1282 b54 b59 b61
  have b52 : v 52 := u3x2 h.g7.c1419 (neg2 b89) (neg2 b80)
  exact u4x4 h.g2.c448 (neg2 b23) (neg2 b24) (neg2 b51) (neg2 b52)

theorem d2011 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 54 ∨ ¬ v 33 ∨ ¬ v 89 ∨ ¬ v 35 ∨ v 63 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b43 : ¬ v 43 := u4x2 h.g2.c487 (neg2 b29) (neg2 b33) (neg2 b47)
  have b49 : ¬ v 49 := u4x3 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b47)
  have b45 : ¬ v 45 := u8x1 (d2008 v h) (neg2 b54) (neg2 b47) (neg2 b33) (neg2 b89) (neg2 b35) b63 b78
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  exact u5x5 (d2007 v h) b45 b75 b49 (neg2 b89) b63

theorem d2012 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 66 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b6 : ¬ v 6 := u3x0 (d2009 v h) (neg2 b66) (neg2 b29)
  have b34 : ¬ v 34 := u3x0 (d2002 v h) (neg2 b66) (neg2 b29)
  have b63 : ¬ v 63 := u2x0 (d1929 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b30 : ¬ v 30 := u3x1 (d1688 v h) (neg2 b66) (neg2 b29)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b28 : ¬ v 28 := u4x1 h.g1.c384 (neg2 b22) (neg2 b29) (neg2 b35)
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b59 : ¬ v 59 := u4x2 h.g3.c702 b6 b63 b14
  have b27 : ¬ v 27 := u3x0 (d1811 v h) (neg2 b22) (neg2 b12)
  have b24 : v 24 := u4x0 h.g4.c894 b63 b27 b28
  have b31 : ¬ v 31 := u4x3 h.g1.c380 (neg2 b22) (neg2 b24) (neg2 b29)
  have b5 : ¬ v 5 := u3x1 (d1772 v h) (neg2 b23) (neg2 b24)
  have b71 : ¬ v 71 := u4x3 h.g5.c974 b31 b63 b34
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b88 : ¬ v 88 := u3x0 h.g7.c1408 (neg2 b70) b31
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b33 : v 33 := u4x1 h.g5.c964 b30 b34 b61
  have b54 : v 54 := u7x0 (d2010 v h) b61 (neg2 b89) (neg2 b24) b59 (neg2 b23) b50
  have b47 : ¬ v 47 := u7x0 (d2011 v h) (neg2 b54) (neg2 b33) (neg2 b89) (neg2 b35) b63 (neg2 b29)
  have b44 : v 44 := u4x0 h.g6.c1174 b47 b59 b61
  have b45 : ¬ v 45 := u4x3 h.g2.c427 (neg2 b23) (neg2 b24) (neg2 b44)
  have b43 : ¬ v 43 := u4x2 h.g2.c421 (neg2 b22) (neg2 b23) (neg2 b44)
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  exact u4x4 (d1645 v h) b43 b47 b77 b62

theorem d2013 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 44 ∨ v 47 ∨ ¬ v 89 ∨ v 24 ∨ ¬ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b43 : ¬ v 43 := u4x2 h.g2.c421 (neg2 b22) (neg2 b23) (neg2 b44)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b63 : ¬ v 63 := u2x0 (d1929 v h) (neg2 b66)
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b49 : v 49 := u5x2 (d2007 v h) b45 b75 (neg2 b89) b63
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b28 : ¬ v 28 := u4x1 h.g2.c431 (neg2 b23) (neg2 b44) (neg2 b49)
  have b13 : ¬ v 13 := u3x1 (d1794 v h) (neg2 b44) (neg2 b49)
  have b46 : v 46 := u4x0 h.g6.c1231 b47 (neg2 b76) b68
  have b67 : ¬ v 67 := u4x2 h.g5.c900 b24 (neg2 b66) b28
  have b7 : v 7 := u3x2 (d1848 v h) b13 b67
  exact u3x3 (d1791 v h) (neg2 b44) (neg2 b7) (neg2 b46)

theorem d2014 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 59 ∨ v 61 ∨ ¬ v 89 ∨ v 24 ∨ ¬ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b63 : ¬ v 63 := u2x0 (d1929 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b44 : v 44 := u4x0 h.g6.c1174 b47 b59 b61
  have b43 : ¬ v 43 := u4x2 h.g2.c421 (neg2 b22) (neg2 b23) (neg2 b44)
  have b45 : v 45 := u6x0 (d2013 v h) (neg2 b44) b47 (neg2 b89) b24 (neg2 b66)
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b60 : v 60 := u4x2 h.g6.c1147 b43 b47 b62
  have b48 : v 48 := u4x2 h.g6.c1153 b43 b47 b62
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b27 : ¬ v 27 := u4x1 h.g2.c430 (neg2 b23) (neg2 b44) (neg2 b48)
  have b28 : ¬ v 28 := u3x0 (d1776 v h) (neg2 b13) (neg2 b23)
  exact u4x4 h.g4.c894 b24 b63 b27 b28

theorem d2015 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 54 ∨ ¬ v 89 ∨ ¬ v 66 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b63 : ¬ v 63 := u2x0 (d1929 v h) (neg2 b66)
  have b30 : ¬ v 30 := u3x1 (d1688 v h) (neg2 b66) (neg2 b29)
  have b34 : ¬ v 34 := u3x0 (d2002 v h) (neg2 b66) (neg2 b29)
  have b35 : ¬ v 35 := u3x0 (d2012 v h) (neg2 b66) (neg2 b29)
  have b33 : v 33 := u4x1 h.g5.c966 b30 b34 b35
  have b31 : v 31 := u4x0 h.g5.c975 b63 b34 b35
  have b52 : ¬ v 52 := u4x2 h.g2.c517 (neg2 b31) (neg2 b33) (neg2 b54)
  have b56 : v 56 := u5x1 (d2004 v h) b52 (neg2 b89) b63 b78
  have b43 : ¬ v 43 := u4x2 h.g2.c487 (neg2 b29) (neg2 b33) (neg2 b47)
  have b45 : ¬ v 45 := u4x2 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b47)
  have b49 : ¬ v 49 := u4x1 h.g3.c587 (neg2 b47) (neg2 b54) (neg2 b56)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  exact u5x5 (d2007 v h) b45 b75 b49 (neg2 b89) b63

theorem d2016 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 89 ∨ v 10 ∨ v 24 ∨ v 6 ∨ ¬ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b63 : ¬ v 63 := u2x0 (d1929 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b59 : v 59 := u6x1 (d2014 v h) b47 b61 (neg2 b89) b24 (neg2 b66)
  have b8 : v 8 := u3x2 (d1867 v h) (neg2 b59) b68
  have b14 : v 14 := u4x3 h.g4.c720 b6 b10 (neg2 b59)
  have b28 : ¬ v 28 := u3x0 (d1812 v h) (neg2 b14) (neg2 b22)
  have b27 : v 27 := u4x2 h.g5.c903 b24 (neg2 b66) b28
  have b67 : ¬ v 67 := u4x2 h.g5.c900 b24 (neg2 b66) b28
  have b11 : ¬ v 11 := u3x1 (d1775 v h) (neg2 b27) (neg2 b23)
  have b46 : v 46 := u4x0 h.g6.c1228 b47 b67 b68
  have b7 : v 7 := u3x2 (d1846 v h) b67 b68
  have b43 : ¬ v 43 := u3x0 (d1827 v h) (neg2 b46) (neg2 b8)
  have b49 : ¬ v 49 := u4x3 h.g1.c249 (neg2 b8) (neg2 b14) (neg2 b46)
  have b13 : ¬ v 13 := u4x1 h.g0.c18 (neg2 b7) (neg2 b8) (neg2 b14)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b45 : v 45 := u5x0 (d2007 v h) b75 b49 (neg2 b89) b63
  have b5 : v 5 := u3x0 (d1845 v h) b11 b13
  exact u4x4 h.g0.c117 (neg2 b5) (neg2 b7) (neg2 b45) (neg2 b46)

theorem d2017 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 54 ∨ v 68 ∨ v 10 ∨ v 24 ∨ v 6 ∨ ¬ v 66 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b8 : v 8 := u3x2 (d1867 v h) (neg2 b59) b68
  have b14 : v 14 := u4x3 h.g4.c720 b6 b10 (neg2 b59)
  have b28 : ¬ v 28 := u3x0 (d1812 v h) (neg2 b14) (neg2 b22)
  have b67 : ¬ v 67 := u4x2 h.g5.c900 b24 (neg2 b66) b28
  have b53 : v 53 := u4x0 h.g7.c1336 b54 b67 b68
  have b7 : v 7 := u3x2 (d1846 v h) b67 b68
  have b56 : ¬ v 56 := u4x3 h.g1.c270 (neg2 b8) (neg2 b14) (neg2 b53)
  have b51 : ¬ v 51 := u3x0 (d1797 v h) (neg2 b7) (neg2 b53)
  have b60 : v 60 := u4x2 h.g6.c1257 b50 b54 b56
  exact u7x7 (d1482 v h) b54 (neg2 b8) (neg2 b59) (neg2 b60) (neg2 b7) b51 (neg2 b53)

theorem d2018 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ ¬ v 51 ∨ v 54 ∨ v 68 ∨ v 10 ∨ v 24 ∨ v 6 ∨ ¬ v 66 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b63 : ¬ v 63 := u2x0 (d1929 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b27 : v 27 := u4x2 h.g5.c903 b24 (neg2 b66) b28
  have b67 : ¬ v 67 := u4x2 h.g5.c900 b24 (neg2 b66) b28
  have b12 : ¬ v 12 := u3x2 (d1811 v h) (neg2 b27) (neg2 b22)
  have b55 : ¬ v 55 := u4x3 h.g2.c451 (neg2 b23) (neg2 b27) (neg2 b51)
  have b8 : v 8 := u4x0 h.g4.c742 b10 b67 b68
  have b53 : v 53 := u4x0 h.g7.c1336 b54 b67 b68
  have b14 : v 14 := u4x3 h.g4.c705 b6 b63 b12
  have b56 : v 56 := u4x3 h.g6.c1263 b50 b54 b55
  exact u4x4 h.g1.c270 (neg2 b8) (neg2 b14) (neg2 b53) (neg2 b56)

theorem d2019 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 66 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b30 : ¬ v 30 := u3x1 (d1688 v h) (neg2 b66) (neg2 b29)
  have b34 : ¬ v 34 := u3x0 (d2002 v h) (neg2 b66) (neg2 b29)
  have b35 : ¬ v 35 := u3x0 (d2012 v h) (neg2 b66) (neg2 b29)
  have b33 : v 33 := u4x1 h.g5.c966 b30 b34 b35
  have b10 : ¬ v 10 := u3x0 (d1816 v h) (neg2 b33) (neg2 b29)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b63 : ¬ v 63 := u2x0 (d1929 v h) (neg2 b66)
  have b31 : v 31 := u4x0 h.g5.c975 b63 b34 b35
  have b24 : ¬ v 24 := u4x1 h.g1.c380 (neg2 b22) (neg2 b29) (neg2 b31)
  have b6 : ¬ v 6 := u3x0 (d2009 v h) (neg2 b66) (neg2 b29)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b47 : v 47 := u6x0 (d2016 v h) (neg2 b89) b10 b24 b6 (neg2 b66)
  have b54 : ¬ v 54 := u5x1 (d2015 v h) (neg2 b47) (neg2 b89) (neg2 b66) (neg2 b29)
  have b59 : ¬ v 59 := u8x0 (d2017 v h) b54 b68 b10 b24 b6 (neg2 b66) b50
  have b51 : v 51 := u4x0 h.g6.c1282 b54 b59 b61
  have b28 : v 28 := u9x0 (d2018 v h) (neg2 b51) b54 b68 b10 b24 b6 (neg2 b66) b50
  have b13 : ¬ v 13 := u3x1 (d1776 v h) (neg2 b28) (neg2 b23)
  have b56 : ¬ v 56 := u4x3 h.g2.c452 (neg2 b23) (neg2 b28) (neg2 b51)
  have b60 : v 60 := u4x2 h.g6.c1257 b50 b54 b56
  have b52 : v 52 := u5x0 (d2004 v h) b56 (neg2 b89) b63 b78
  have b5 : v 5 := u3x0 (d1842 v h) b13 (neg2 b60)
  exact u3x3 (d1796 v h) (neg2 b5) (neg2 b52) (neg2 b51)

theorem d2020 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ v 54 ∨ ¬ v 88 ∨ v 26 ∨ v 10 ∨ v 24 ∨ v 6 ∨ v 63 ∨ ¬ v 23 ∨ ¬ v 22 ∨ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b67 : ¬ v 67 := u3x1 h.g7.c1407 (neg2 b88) b24
  have b14 : ¬ v 14 := u3x1 (d1812 v h) (neg2 b28) (neg2 b22)
  have b13 : ¬ v 13 := u3x1 (d1776 v h) (neg2 b28) (neg2 b23)
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b8 : v 8 := u4x0 h.g4.c744 b10 b67 b14
  have b7 : v 7 := u3x2 (d1848 v h) b13 b67
  have b27 : ¬ v 27 := u3x0 (d1811 v h) (neg2 b22) (neg2 b12)
  have b11 : ¬ v 11 := u4x1 h.g0.c17 (neg2 b7) (neg2 b8) (neg2 b12)
  have b68 : ¬ v 68 := u4x3 h.g5.c911 b24 b26 b27
  have b5 : v 5 := u3x0 (d1845 v h) b11 b13
  have b53 : v 53 := u4x0 h.g7.c1336 b54 b67 b68
  have b55 : ¬ v 55 := u4x3 h.g1.c269 (neg2 b8) (neg2 b12) (neg2 b53)
  have b52 : ¬ v 52 := u4x2 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b53)
  exact u5x5 (d1990 v h) b52 (neg2 b88) b55 b63 b78

theorem d2021 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 88 ∨ v 26 ∨ v 10 ∨ v 24 ∨ v 6 ∨ ¬ v 66 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b63 : ¬ v 63 := u2x0 (d1929 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b28 : ¬ v 28 := u11x0 (d2020 v h) b54 (neg2 b88) b26 b10 b24 b6 b63 (neg2 b23) (neg2 b22) b78
  have b27 : v 27 := u4x2 h.g5.c903 b24 (neg2 b66) b28
  have b11 : ¬ v 11 := u3x1 (d1775 v h) (neg2 b27) (neg2 b23)
  have b12 : ¬ v 12 := u3x2 (d1811 v h) (neg2 b27) (neg2 b22)
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  have b51 : v 51 := u4x0 h.g6.c1282 b54 b59 b61
  have b55 : ¬ v 55 := u4x3 h.g2.c451 (neg2 b23) (neg2 b27) (neg2 b51)
  have b52 : v 52 := u5x0 (d1990 v h) (neg2 b88) b55 b63 b78
  have b62 : v 62 := u4x3 h.g6.c1261 b50 b54 b55
  have b5 : ¬ v 5 := u3x0 (d1796 v h) (neg2 b52) (neg2 b51)
  exact u3x3 (d1844 v h) (neg2 b62) b5 b11

theorem d2022 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 66 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b30 : ¬ v 30 := u3x1 (d1688 v h) (neg2 b66) (neg2 b29)
  have b34 : ¬ v 34 := u3x0 (d2002 v h) (neg2 b66) (neg2 b29)
  have b35 : ¬ v 35 := u3x0 (d2012 v h) (neg2 b66) (neg2 b29)
  have b33 : v 33 := u4x1 h.g5.c966 b30 b34 b35
  have b63 : ¬ v 63 := u2x0 (d1929 v h) (neg2 b66)
  have b31 : v 31 := u4x0 h.g5.c975 b63 b34 b35
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b6 : ¬ v 6 := u3x0 (d2009 v h) (neg2 b66) (neg2 b29)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b24 : ¬ v 24 := u4x1 h.g1.c380 (neg2 b22) (neg2 b29) (neg2 b31)
  have b10 : ¬ v 10 := u3x0 (d1816 v h) (neg2 b33) (neg2 b29)
  have b26 : ¬ v 26 := u4x1 h.g1.c382 (neg2 b22) (neg2 b29) (neg2 b33)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u3x0 (d2019 v h) (neg2 b66) (neg2 b29)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b54 : v 54 := u8x0 (d2021 v h) (neg2 b88) b26 b10 b24 b6 (neg2 b66) b50
  have b52 : ¬ v 52 := u4x2 h.g2.c517 (neg2 b31) (neg2 b33) (neg2 b54)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b43 : ¬ v 43 := u4x2 h.g2.c487 (neg2 b29) (neg2 b33) (neg2 b47)
  have b45 : ¬ v 45 := u4x2 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b47)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  exact u7x7 (d1575 v h) (neg2 b77) b63 b52 b45 (neg2 b47) (neg2 b54) b78

theorem d2023 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 47 ∨ ¬ v 88 ∨ v 26 ∨ v 24 ∨ v 6 ∨ v 87 ∨ ¬ v 23 ∨ ¬ v 22 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b67 : ¬ v 67 := u3x1 h.g7.c1407 (neg2 b88) b24
  have b44 : v 44 := u6x5 (d1517 v h) b59 b45 b6 b47 b87
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b43 : ¬ v 43 := u4x2 h.g2.c421 (neg2 b22) (neg2 b23) (neg2 b44)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b48 : v 48 := u4x2 h.g6.c1154 b43 b47 (neg2 b77)
  have b46 : v 46 := u4x0 h.g6.c1229 b47 b67 (neg2 b77)
  have b27 : ¬ v 27 := u4x1 h.g2.c430 (neg2 b23) (neg2 b44) (neg2 b48)
  have b7 : ¬ v 7 := u3x1 (d1791 v h) (neg2 b44) (neg2 b46)
  have b68 : ¬ v 68 := u4x3 h.g5.c911 b24 b26 b27
  exact u3x3 (d1846 v h) b67 b68 b7

theorem d2024 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 43 ∨ ¬ v 45 ∨ v 47 ∨ v 59 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : v 60 := u4x2 h.g6.c1148 b43 b47 (neg2 b77)
  have b44 : v 44 := u4x0 h.g6.c1175 b47 b59 (neg2 b77)
  have b5 : v 5 := u3x2 h.g7.c1405 (neg2 b88) (neg2 b60)
  exact u3x3 (d1790 v h) (neg2 b44) (neg2 b5) (neg2 b45)

theorem d2025 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 45 ∨ v 24 ∨ ¬ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b28 : ¬ v 28 := u4x1 h.g2.c431 (neg2 b23) (neg2 b44) (neg2 b49)
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  have b27 : v 27 := u4x2 h.g5.c903 b24 (neg2 b66) b28
  exact u3x3 (d1775 v h) (neg2 b27) (neg2 b11) (neg2 b23)

theorem d2026 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b30 : ¬ v 30 := u3x1 (d1688 v h) (neg2 b66) (neg2 b29)
  have b63 : ¬ v 63 := u2x0 (d1929 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b34 : ¬ v 34 := u3x0 (d2002 v h) (neg2 b66) (neg2 b29)
  have b6 : ¬ v 6 := u3x0 (d2009 v h) (neg2 b66) (neg2 b29)
  have b35 : ¬ v 35 := u3x0 (d2012 v h) (neg2 b66) (neg2 b29)
  have b31 : v 31 := u4x0 h.g5.c975 b63 b34 b35
  have b33 : v 33 := u4x1 h.g5.c966 b30 b34 b35
  have b24 : ¬ v 24 := u4x1 h.g1.c380 (neg2 b22) (neg2 b29) (neg2 b31)
  have b26 : ¬ v 26 := u4x1 h.g1.c382 (neg2 b22) (neg2 b29) (neg2 b33)
  have b89 : ¬ v 89 := u3x0 (d2019 v h) (neg2 b66) (neg2 b29)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b67 : ¬ v 67 := u3x1 h.g7.c1407 (neg2 b88) b24
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b47 : ¬ v 47 := u3x0 (d2022 v h) (neg2 b66) (neg2 b29)
  have b45 : v 45 := u9x0 (d2023 v h) b47 (neg2 b88) b26 b24 b6 b87 (neg2 b23) (neg2 b22)
  have b43 : ¬ v 43 := u4x2 h.g2.c485 (neg2 b29) (neg2 b31) (neg2 b45)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b77 : ¬ v 77 := u6x0 (d2024 v h) b43 (neg2 b45) b47 b59 (neg2 b88)
  have b62 : v 62 := u4x3 (d1645 v h) b43 b47 b77
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b7 : v 7 := u3x2 (d1847 v h) b67 (neg2 b62)
  have b49 : v 49 := u4x3 h.g6.c1152 b43 b47 (neg2 b76)
  have b44 : ¬ v 44 := u6x0 (d2025 v h) (neg2 b49) (neg2 b62) (neg2 b45) b24 (neg2 b66)
  have b61 : v 61 := u4x3 h.g6.c1177 b44 b47 (neg2 b76)
  have b12 : v 12 := u3x1 (d1862 v h) (neg2 b61) b6
  have b8 : v 8 := u3x2 (d1865 v h) b67 (neg2 b61)
  have b27 : ¬ v 27 := u3x0 (d1811 v h) (neg2 b22) (neg2 b12)
  have b11 : ¬ v 11 := u4x1 h.g0.c17 (neg2 b7) (neg2 b8) (neg2 b12)
  have b68 : ¬ v 68 := u4x3 h.g5.c911 b24 b26 b27
  have b5 : v 5 := u3x1 (d1844 v h) (neg2 b62) b11
  have b46 : v 46 := u4x0 h.g6.c1228 b47 b67 b68
  exact u4x4 h.g0.c117 (neg2 b5) (neg2 b7) (neg2 b45) (neg2 b46)

theorem d2027 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 14 ∨ v 67 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b21 : ¬ v 21 := u3x0 (d1806 v h) (neg2 b14) (neg2 b15)
  have b18 : ¬ v 18 := u6x3 (d1635 v h) (neg2 b29) b67 (neg2 b14) b66 (neg2 b15)
  exact u4x4 h.g4.c807 b18 b66 b67 b21

theorem d2028 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 44 ∨ ¬ v 33 ∨ v 61 ∨ ¬ v 45 ∨ v 59 ∨ ¬ v 31 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b54 : ¬ v 54 := u4x3 h.g2.c517 (neg2 b31) (neg2 b33) (neg2 b52)
  have b51 : ¬ v 51 := u4x2 h.g3.c574 (neg2 b44) (neg2 b45) (neg2 b52)
  exact u4x4 h.g6.c1282 b51 b54 b59 b61

theorem d2029 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 45 ∨ v 47 ∨ ¬ v 88 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b43 : ¬ v 43 := u4x2 h.g2.c485 (neg2 b29) (neg2 b31) (neg2 b45)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b77 : ¬ v 77 := u6x0 (d2024 v h) b43 (neg2 b45) b47 b59 (neg2 b88)
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b49 : v 49 := u4x3 h.g6.c1152 b43 b47 (neg2 b76)
  have b35 : ¬ v 35 := u4x1 h.g2.c498 (neg2 b31) (neg2 b45) (neg2 b49)
  have b62 : v 62 := u4x3 (d1645 v h) b43 b47 b77
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b67 : ¬ v 67 := u3x1 h.g7.c1407 (neg2 b88) b24
  have b91 : ¬ v 91 := u2x0 h.g8.c1429 b67
  have b32 : v 32 := u4x0 h.g5.c996 b66 b67 b35
  have b7 : v 7 := u3x2 (d1847 v h) b67 (neg2 b62)
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b8 : ¬ v 8 := u3x0 (d1815 v h) (neg2 b32) (neg2 b29)
  have b5 : ¬ v 5 := u4x0 h.g0.c75 (neg2 b7) (neg2 b31) (neg2 b32)
  have b30 : ¬ v 30 := u3x2 (d1779 v h) (neg2 b7) (neg2 b32)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b14 : v 14 := u3x1 (d1866 v h) b67 b8
  have b61 : ¬ v 61 := u3x1 (d1865 v h) b67 b8
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  have b60 : ¬ v 60 := u3x2 (d1841 v h) b5 (neg2 b62)
  have b33 : v 33 := u4x1 h.g5.c960 b30 b59 b35
  have b44 : v 44 := u4x0 h.g6.c1174 b47 b59 b61
  have b15 : ¬ v 15 := u4x0 (d2027 v h) (neg2 b14) b67 (neg2 b29)
  have b63 : ¬ v 63 := u2x0 (d1873 v h) b15
  have b27 : v 27 := u4x2 h.g4.c893 b24 b63 (neg2 b68)
  have b23 : ¬ v 23 := u3x2 (d1775 v h) (neg2 b27) (neg2 b11)
  have b26 : v 26 := u4x1 h.g4.c878 b23 b59 (neg2 b68)
  have b52 : ¬ v 52 := u7x0 (d2028 v h) (neg2 b44) (neg2 b33) b61 (neg2 b45) b59 (neg2 b31)
  have b79 : ¬ v 79 := u3x1 h.g7.c1411 (neg2 b88) b52
  have b55 : v 55 := u5x2 (d1990 v h) b52 (neg2 b88) b63 b78
  have b54 : v 54 := u4x1 (d1672 v h) b50 b79 b60
  exact u4x4 h.g2.c460 (neg2 b26) (neg2 b27) (neg2 b54) (neg2 b55)

theorem d2030 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 22 ∨ ¬ v 24 ∨ v 35 ∨ ¬ v 62 ∨ v 59 ∨ ¬ v 31 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b91 : ¬ v 91 := u2x0 h.g8.c1429 b67
  have b32 : v 32 := u4x0 h.g5.c996 b66 b67 b35
  have b7 : v 7 := u3x2 (d1847 v h) b67 (neg2 b62)
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b5 : ¬ v 5 := u4x0 h.g0.c75 (neg2 b7) (neg2 b31) (neg2 b32)
  have b30 : ¬ v 30 := u3x2 (d1779 v h) (neg2 b7) (neg2 b32)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b60 : ¬ v 60 := u3x2 (d1841 v h) b5 (neg2 b62)
  have b33 : v 33 := u4x1 h.g5.c960 b30 b59 b35
  have b26 : v 26 := u4x1 h.g4.c851 b22 b60 (neg2 b68)
  exact u4x4 h.g1.c391 (neg2 b24) (neg2 b26) (neg2 b31) (neg2 b33)

theorem d2031 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ v 47 ∨ ¬ v 88 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b43 : ¬ v 43 := u4x2 h.g2.c485 (neg2 b29) (neg2 b31) (neg2 b45)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b77 : ¬ v 77 := u6x0 (d2024 v h) b43 (neg2 b45) b47 b59 (neg2 b88)
  have b62 : v 62 := u4x3 (d1645 v h) b43 b47 b77
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b49 : v 49 := u4x3 h.g6.c1152 b43 b47 (neg2 b76)
  have b35 : ¬ v 35 := u4x1 h.g2.c498 (neg2 b31) (neg2 b45) (neg2 b49)
  have b24 : v 24 := u6x0 (d2029 v h) (neg2 b45) b47 (neg2 b88) (neg2 b31) (neg2 b29)
  have b22 : ¬ v 22 := u4x0 h.g1.c380 (neg2 b24) (neg2 b29) (neg2 b31)
  have b28 : ¬ v 28 := u4x1 h.g2.c435 (neg2 b24) (neg2 b45) (neg2 b49)
  have b67 : v 67 := u8x0 (d2030 v h) b22 (neg2 b24) b35 (neg2 b62) b59 (neg2 b31) b66
  have b26 : v 26 := u4x1 h.g4.c855 b22 (neg2 b67) b28
  have b33 : ¬ v 33 := u4x3 h.g1.c391 (neg2 b24) (neg2 b26) (neg2 b31)
  have b30 : v 30 := u4x0 h.g5.c960 b33 b59 b35
  have b5 : ¬ v 5 := u3x1 (d1778 v h) (neg2 b31) (neg2 b30)
  have b44 : ¬ v 44 := u4x2 h.g2.c490 (neg2 b30) (neg2 b31) (neg2 b45)
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  have b61 : v 61 := u4x3 h.g6.c1177 b44 b47 (neg2 b76)
  have b34 : ¬ v 34 := u3x2 (d1781 v h) (neg2 b11) (neg2 b30)
  have b32 : v 32 := u4x0 h.g5.c1002 b66 b34 b35
  have b8 : ¬ v 8 := u3x0 (d1815 v h) (neg2 b32) (neg2 b29)
  have b46 : ¬ v 46 := u4x3 h.g2.c495 (neg2 b31) (neg2 b32) (neg2 b45)
  have b92 : ¬ v 92 := u3x0 h.g8.c1439 (neg2 b61) b8
  have b91 : ¬ v 91 := u3x0 h.g8.c1435 (neg2 b76) b46
  exact u3x3 h.g7.c1420 b90 b91 b92

theorem d2032 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ v 47 ∨ ¬ v 88 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b45 : ¬ v 45 := u5x0 (d2031 v h) b47 (neg2 b88) (neg2 b31) (neg2 b29)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b44 : v 44 := u6x5 (d1517 v h) b59 b45 b6 b47 b87
  have b75 : ¬ v 75 := u3x0 (d1712 v h) (neg2 b30) (neg2 b29)
  have b5 : ¬ v 5 := u3x1 (d1778 v h) (neg2 b31) (neg2 b30)
  have b43 : ¬ v 43 := u4x2 h.g2.c484 (neg2 b29) (neg2 b30) (neg2 b44)
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b60 : ¬ v 60 := u3x1 h.g7.c1405 (neg2 b88) b5
  exact u4x4 h.g6.c1148 b43 b47 b60 (neg2 b77)

theorem d2033 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 60 ∨ v 76 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b77 : ¬ v 77 := u4x3 h.g6.c1148 b43 b47 b60
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d2034 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 12 ∨ ¬ v 35 ∨ v 45 ∨ v 47 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : ¬ v 49 := u4x3 h.g2.c489 (neg2 b29) (neg2 b35) (neg2 b43)
  have b48 : ¬ v 48 := u3x0 (d1829 v h) (neg2 b43) (neg2 b12)
  exact u4x4 h.g6.c1209 b45 b47 b48 b49

theorem d2035 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 47 ∨ ¬ v 88 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b30 : ¬ v 30 := u5x0 (d2032 v h) b47 (neg2 b88) (neg2 b31) (neg2 b29)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b45 : ¬ v 45 := u5x0 (d2031 v h) b47 (neg2 b88) (neg2 b31) (neg2 b29)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b44 : v 44 := u6x5 (d1517 v h) b59 b45 b6 b47 b87
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b35 : v 35 := u4x3 h.g5.c960 b30 b33 b59
  have b61 : v 61 := u4x3 h.g5.c958 b30 b33 b59
  have b71 : ¬ v 71 := u4x3 h.g5.c959 b30 b33 b59
  have b12 : v 12 := u3x1 (d1862 v h) (neg2 b61) b6
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b43 : ¬ v 43 := u6x0 (d2034 v h) (neg2 b12) (neg2 b35) b45 b47 (neg2 b29)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b60 : v 60 := u4x1 (d2033 v h) b43 b76 b47
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b5 : v 5 := u3x2 h.g7.c1405 (neg2 b88) (neg2 b60)
  have b48 : v 48 := u4x2 h.g6.c1154 b43 b47 (neg2 b77)
  have b13 : ¬ v 13 := u4x1 h.g0.c78 (neg2 b5) (neg2 b31) (neg2 b35)
  have b11 : ¬ v 11 := u3x1 (d1793 v h) (neg2 b44) (neg2 b48)
  have b7 : v 7 := u3x0 (d1854 v h) b11 b13
  have b46 : ¬ v 46 := u3x2 (d1791 v h) (neg2 b44) (neg2 b7)
  have b32 : ¬ v 32 := u4x3 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31)
  have b92 : ¬ v 92 := u3x0 h.g8.c1443 (neg2 b77) b46
  have b91 : ¬ v 91 := u3x0 h.g8.c1433 (neg2 b70) b32
  exact u3x3 h.g7.c1420 b90 b91 b92

theorem d2036 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ v 35 ∨ v 68 ∨ v 26 ∨ ¬ v 24 ∨ ¬ v 88 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b5 : v 5 := u3x2 h.g7.c1405 (neg2 b88) (neg2 b60)
  have b7 : v 7 := u3x2 (d1849 v h) (neg2 b60) b68
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31)
  have b61 : v 61 := u4x3 h.g4.c877 b23 b26 b59
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  have b12 : v 12 := u3x1 (d1862 v h) (neg2 b61) b6
  exact u3x3 (d1817 v h) (neg2 b34) (neg2 b12) (neg2 b29)

theorem d2037 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 43 ∨ v 35 ∨ v 68 ∨ v 47 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b48 : ¬ v 48 := u3x0 (d1829 v h) (neg2 b43) (neg2 b12)
  have b32 : v 32 := u4x0 h.g5.c1002 b66 b34 b35
  have b46 : v 46 := u4x0 h.g6.c1234 b47 b48 b68
  exact u4x4 h.g2.c486 (neg2 b29) (neg2 b32) (neg2 b43) (neg2 b46)

theorem d2038 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 47 ∨ ¬ v 88 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : v 33 := u5x0 (d2035 v h) b47 (neg2 b88) (neg2 b31) (neg2 b29)
  have b45 : ¬ v 45 := u5x0 (d2031 v h) b47 (neg2 b88) (neg2 b31) (neg2 b29)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b22 : ¬ v 22 := u4x0 h.g1.c380 (neg2 b24) (neg2 b29) (neg2 b31)
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b68 : ¬ v 68 := u4x3 h.g4.c854 b22 b26 (neg2 b67)
  have b28 : v 28 := u4x3 h.g4.c855 b22 b26 (neg2 b67)
  have b35 : ¬ v 35 := u4x3 h.g1.c393 (neg2 b24) (neg2 b28) (neg2 b31)
  have b60 : ¬ v 60 := u8x0 (d2036 v h) b35 b68 b26 (neg2 b24) (neg2 b88) (neg2 b31) (neg2 b29)
  have b43 : v 43 := u4x0 (d2033 v h) b60 b76 b47
  have b12 : ¬ v 12 := u6x0 (d2037 v h) (neg2 b43) b35 b68 b47 (neg2 b29)
  have b14 : v 14 := u3x0 (d1863 v h) b12 b6
  have b8 : v 8 := u3x2 (d1870 v h) b68 b12
  have b49 : ¬ v 49 := u3x1 (d1830 v h) (neg2 b43) (neg2 b14)
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b48 : v 48 := u4x2 h.g6.c1209 b45 b47 b49
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  exact u4x4 h.g2.c488 (neg2 b29) (neg2 b34) (neg2 b43) (neg2 b48)

theorem d2039 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 43 ∨ v 67 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b8 : ¬ v 8 := u3x0 (d1815 v h) (neg2 b32) (neg2 b29)
  have b46 : ¬ v 46 := u4x3 h.g2.c486 (neg2 b29) (neg2 b32) (neg2 b43)
  have b14 : v 14 := u3x1 (d1866 v h) b67 b8
  have b49 : v 49 := u4x3 h.g6.c1212 b46 b66 b67
  exact u3x3 (d1830 v h) (neg2 b43) (neg2 b49) (neg2 b14)

theorem d2040 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 67 ∨ v 45 ∨ v 47 ∨ v 6 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b32 : ¬ v 32 := u4x0 (d2039 v h) (neg2 b43) b67 (neg2 b29)
  have b35 : v 35 := u4x3 h.g5.c996 b32 b66 b67
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b12 : ¬ v 12 := u6x1 (d2034 v h) (neg2 b43) (neg2 b35) b45 b47 (neg2 b29)
  exact u3x3 (d1863 v h) b14 b12 b6

theorem d2041 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 88 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b45 : ¬ v 45 := u5x0 (d2031 v h) b47 (neg2 b88) (neg2 b31) (neg2 b29)
  have b44 : v 44 := u6x5 (d1517 v h) b59 b45 b6 b47 b87
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b33 : v 33 := u5x0 (d2035 v h) b47 (neg2 b88) (neg2 b31) (neg2 b29)
  have b67 : ¬ v 67 := u5x0 (d2038 v h) b47 (neg2 b88) (neg2 b31) (neg2 b29)
  have b91 : ¬ v 91 := u2x0 h.g8.c1429 b67
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b43 : ¬ v 43 := u6x0 (d2040 v h) b67 b45 b47 b6 (neg2 b29)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b60 : v 60 := u4x1 (d2033 v h) b43 b76 b47
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b5 : v 5 := u3x2 h.g7.c1405 (neg2 b88) (neg2 b60)
  have b48 : v 48 := u4x2 h.g6.c1154 b43 b47 (neg2 b77)
  have b46 : v 46 := u4x0 h.g6.c1211 b66 b67 (neg2 b77)
  have b7 : ¬ v 7 := u3x1 (d1791 v h) (neg2 b44) (neg2 b46)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 h.g8.c1438 (neg2 b92) b7
  have b35 : ¬ v 35 := u4x3 h.g0.c78 (neg2 b5) (neg2 b13) (neg2 b31)
  have b32 : v 32 := u4x0 h.g5.c996 b66 b67 b35
  have b8 : ¬ v 8 := u3x0 (d1815 v h) (neg2 b32) (neg2 b29)
  have b14 : v 14 := u3x1 (d1866 v h) b67 b8
  have b39 : v 39 := u8x0 (d1631 v h) (neg2 b13) (neg2 b14) b67 (neg2 b5) (neg2 b88) (neg2 b92) b66
  have b40 : ¬ v 40 := u4x3 h.g2.c478 (neg2 b32) (neg2 b33) (neg2 b39)
  have b36 : ¬ v 36 := u4x2 h.g2.c465 (neg2 b29) (neg2 b32) (neg2 b39)
  have b41 : ¬ v 41 := u4x1 h.g3.c542 (neg2 b39) (neg2 b46) (neg2 b48)
  exact u4x4 h.g5.c1045 b36 b40 b41 b62

theorem d2042 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 67 ∨ ¬ v 32 ∨ v 35 ∨ v 75 ∨ ¬ v 88 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b8 : ¬ v 8 := u3x0 (d1815 v h) (neg2 b32) (neg2 b29)
  have b14 : v 14 := u3x1 (d1866 v h) b67 b8
  have b15 : ¬ v 15 := u4x0 (d2027 v h) (neg2 b14) b67 (neg2 b29)
  have b63 : ¬ v 63 := u2x0 (d1873 v h) b15
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b91 : ¬ v 91 := u2x0 h.g8.c1429 b67
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b47 : v 47 := u4x0 (d2041 v h) (neg2 b88) (neg2 b31) (neg2 b29)
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b48 : v 48 := u4x2 h.g6.c1190 b45 b63 (neg2 b77)
  have b46 : v 46 := u4x0 h.g6.c1211 b66 b67 (neg2 b77)
  have b33 : ¬ v 33 := u4x1 h.g2.c499 (neg2 b32) (neg2 b46) (neg2 b47)
  have b30 : v 30 := u4x0 h.g5.c960 b33 b59 b35
  have b5 : ¬ v 5 := u3x1 (d1778 v h) (neg2 b31) (neg2 b30)
  have b7 : ¬ v 7 := u3x0 (d1779 v h) (neg2 b32) (neg2 b30)
  have b60 : ¬ v 60 := u3x1 h.g7.c1405 (neg2 b88) b5
  have b62 : ¬ v 62 := u3x1 h.g8.c1438 (neg2 b92) b7
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  have b19 : v 19 := u4x1 h.g4.c769 b15 b60 b62
  have b55 : ¬ v 55 := u4x3 h.g3.c586 (neg2 b47) (neg2 b48) (neg2 b54)
  have b53 : ¬ v 53 := u4x2 h.g3.c583 (neg2 b46) (neg2 b47) (neg2 b54)
  have b18 : ¬ v 18 := u4x0 h.g1.c352 (neg2 b19) (neg2 b46) (neg2 b47)
  have b56 : v 56 := u4x3 h.g7.c1326 b53 b66 b55
  have b21 : v 21 := u4x3 h.g4.c810 b18 b66 (neg2 b64)
  exact u4x4 h.g1.c377 (neg2 b19) (neg2 b21) (neg2 b54) (neg2 b56)

theorem d2043 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ ¬ v 32 ∨ v 35 ∨ v 75 ∨ ¬ v 88 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : ¬ v 8 := u3x0 (d1815 v h) (neg2 b32) (neg2 b29)
  have b47 : v 47 := u4x0 (d2041 v h) (neg2 b88) (neg2 b31) (neg2 b29)
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b91 : ¬ v 91 := u2x0 h.g8.c1429 b67
  have b14 : v 14 := u3x1 (d1866 v h) b67 b8
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b15 : ¬ v 15 := u4x0 (d2027 v h) (neg2 b14) b67 (neg2 b29)
  have b45 : v 45 := u8x0 (d2042 v h) b67 (neg2 b32) b35 b75 (neg2 b88) (neg2 b31) (neg2 b29)
  have b33 : ¬ v 33 := u4x1 h.g2.c496 (neg2 b31) (neg2 b45) (neg2 b47)
  have b46 : ¬ v 46 := u4x3 h.g2.c495 (neg2 b31) (neg2 b32) (neg2 b45)
  have b30 : v 30 := u4x0 h.g5.c960 b33 b59 b35
  have b49 : v 49 := u4x3 h.g6.c1212 b46 b66 b67
  have b5 : ¬ v 5 := u3x1 (d1778 v h) (neg2 b31) (neg2 b30)
  have b7 : ¬ v 7 := u3x0 (d1779 v h) (neg2 b32) (neg2 b30)
  have b60 : ¬ v 60 := u3x1 h.g7.c1405 (neg2 b88) b5
  have b62 : ¬ v 62 := u3x1 h.g8.c1438 (neg2 b92) b7
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  have b19 : v 19 := u4x1 h.g4.c769 b15 b60 b62
  have b56 : ¬ v 56 := u4x3 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b54)
  have b21 : ¬ v 21 := u4x1 h.g1.c356 (neg2 b19) (neg2 b47) (neg2 b49)
  have b53 : v 53 := u4x0 h.g7.c1320 b66 b67 b56
  have b18 : v 18 := u4x0 h.g4.c807 b66 b67 b21
  exact u4x4 h.g1.c373 (neg2 b18) (neg2 b19) (neg2 b53) (neg2 b54)

theorem d2044 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 63 ∨ v 60 ∨ v 76 ∨ v 46 ∨ ¬ v 45 ∨ v 43 ∨ ¬ v 47 ∨ ¬ v 88 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b55 : ¬ v 55 := u7x3 (d1676 v h) b43 b76 b46 b66 (neg2 b54) b60
  have b52 : ¬ v 52 := u4x2 h.g3.c580 (neg2 b45) (neg2 b47) (neg2 b54)
  exact u5x5 (d1990 v h) b52 (neg2 b88) b55 b63 b78

theorem d2045 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 32 ∨ v 35 ∨ v 43 ∨ ¬ v 88 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b67 : v 67 := u7x0 (d2043 v h) (neg2 b32) b35 b75 (neg2 b88) (neg2 b31) (neg2 b29)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b22 : ¬ v 22 := u4x0 h.g1.c380 (neg2 b24) (neg2 b29) (neg2 b31)
  have b47 : v 47 := u4x0 (d2041 v h) (neg2 b88) (neg2 b31) (neg2 b29)
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b46 : ¬ v 46 := u4x3 h.g2.c495 (neg2 b31) (neg2 b32) (neg2 b45)
  have b26 : ¬ v 26 := u4x1 h.g2.c433 (neg2 b24) (neg2 b45) (neg2 b47)
  have b68 : ¬ v 68 := u4x3 h.g4.c854 b22 b26 (neg2 b67)
  have b28 : v 28 := u4x3 h.g4.c855 b22 b26 (neg2 b67)
  have b18 : v 18 := u4x0 h.g4.c808 b66 (neg2 b64) b68
  have b76 : ¬ v 76 := u4x2 h.g6.c1213 b46 b66 b68
  have b60 : ¬ v 60 := u8x0 (d2036 v h) b35 b68 b26 (neg2 b24) (neg2 b88) (neg2 b31) (neg2 b29)
  have b15 : ¬ v 15 := u4x0 h.g1.c297 (neg2 b18) (neg2 b29) (neg2 b32)
  have b63 : ¬ v 63 := u2x0 (d1873 v h) b15
  have b54 : ¬ v 54 := u10x0 (d2044 v h) b63 b60 b76 b46 (neg2 b45) b43 (neg2 b47) (neg2 b88) (neg2 b29)
  have b56 : v 56 := u4x3 h.g6.c1257 b50 b54 b60
  have b79 : v 79 := u4x2 (d1672 v h) b50 b54 b60
  have b52 : ¬ v 52 := u4x2 h.g2.c456 (neg2 b24) (neg2 b28) (neg2 b56)
  exact u3x3 h.g7.c1411 (neg2 b88) (neg2 b79) b52

theorem d2046 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 91 ∨ ¬ v 32 ∨ ¬ v 88 ∨ ¬ v 31 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b52 : v 52 := u3x2 h.g7.c1411 (neg2 b88) (neg2 b79)
  have b53 : v 53 := u3x2 h.g8.c1436 (neg2 b91) (neg2 b79)
  exact u4x4 h.g2.c516 (neg2 b31) (neg2 b32) (neg2 b52) (neg2 b53)

theorem d2047 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 79 ∨ v 63 ∨ v 46 ∨ v 76 ∨ v 45 ∨ ¬ v 32 ∨ v 43 ∨ ¬ v 47 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b54 : v 54 := u4x1 (d1672 v h) b50 b79 b60
  have b55 : ¬ v 55 := u7x3 (d1676 v h) b43 b76 b46 b66 (neg2 b54) b60
  have b52 : v 52 := u7x2 (d1575 v h) (neg2 b77) b63 b45 (neg2 b47) (neg2 b54) b78
  have b53 : v 53 := u4x0 h.g7.c1325 b66 b55 (neg2 b80)
  exact u4x4 h.g2.c516 (neg2 b31) (neg2 b32) (neg2 b52) (neg2 b53)

theorem d2048 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 45 ∨ ¬ v 32 ∨ v 43 ∨ ¬ v 88 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b47 : v 47 := u4x0 (d2041 v h) (neg2 b88) (neg2 b31) (neg2 b29)
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b92 : ¬ v 92 := u3x0 h.g8.c1443 (neg2 b77) b46
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b15 : ¬ v 15 := u4x0 h.g1.c297 (neg2 b18) (neg2 b29) (neg2 b32)
  have b63 : ¬ v 63 := u2x0 (d1873 v h) b15
  have b79 : ¬ v 79 := u5x0 (d2046 v h) (neg2 b91) (neg2 b32) (neg2 b88) (neg2 b31)
  have b60 : v 60 := u11x0 (d2047 v h) b79 b63 b46 b76 b45 (neg2 b32) b43 (neg2 b47) (neg2 b31) (neg2 b29)
  have b5 : v 5 := u3x2 h.g7.c1405 (neg2 b88) (neg2 b60)
  have b7 : v 7 := u3x2 h.g8.c1430 (neg2 b91) (neg2 b60)
  exact u4x4 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31) (neg2 b32)

theorem d2049 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 60 ∨ ¬ v 30 ∨ ¬ v 46 ∨ ¬ v 77 ∨ v 45 ∨ ¬ v 32 ∨ ¬ v 47 ∨ ¬ v 64 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b54 : v 54 := u4x1 (d1672 v h) b50 b79 b60
  have b53 : ¬ v 53 := u4x2 h.g3.c583 (neg2 b46) (neg2 b47) (neg2 b54)
  have b92 : ¬ v 92 := u3x0 h.g8.c1444 (neg2 b80) b53
  have b55 : v 55 := u4x2 h.g7.c1325 b53 b66 (neg2 b80)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b48 : ¬ v 48 := u4x1 h.g3.c586 (neg2 b47) (neg2 b54) (neg2 b55)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b63 : v 63 := u4x1 h.g6.c1190 b45 b48 (neg2 b77)
  have b16 : ¬ v 16 := u4x0 h.g1.c302 (neg2 b18) (neg2 b30) (neg2 b32)
  exact u2x2 (d1879 v h) (neg2 b63) b16

theorem d2050 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 35 ∨ v 43 ∨ ¬ v 88 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b47 : v 47 := u4x0 (d2041 v h) (neg2 b88) (neg2 b31) (neg2 b29)
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b67 : v 67 := u7x0 (d2043 v h) (neg2 b32) b35 b75 (neg2 b88) (neg2 b31) (neg2 b29)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b22 : ¬ v 22 := u4x0 h.g1.c380 (neg2 b24) (neg2 b29) (neg2 b31)
  have b45 : ¬ v 45 := u7x0 (d2045 v h) (neg2 b32) b35 b43 (neg2 b88) (neg2 b31) (neg2 b29)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b46 : v 46 := u7x0 (d2048 v h) b45 (neg2 b32) b43 (neg2 b88) (neg2 b31) (neg2 b29)
  have b33 : ¬ v 33 := u4x1 h.g2.c499 (neg2 b32) (neg2 b46) (neg2 b47)
  have b30 : v 30 := u4x0 h.g5.c960 b33 b59 b35
  have b5 : ¬ v 5 := u3x1 (d1778 v h) (neg2 b31) (neg2 b30)
  have b7 : ¬ v 7 := u3x0 (d1779 v h) (neg2 b32) (neg2 b30)
  have b60 : ¬ v 60 := u3x1 h.g7.c1405 (neg2 b88) b5
  have b79 : v 79 := u10x0 (d2049 v h) b60 (neg2 b30) (neg2 b46) (neg2 b77) b45 (neg2 b32) (neg2 b47) (neg2 b64) (neg2 b29)
  have b52 : v 52 := u3x2 h.g7.c1411 (neg2 b88) (neg2 b79)
  have b91 : ¬ v 91 := u5x1 (d2046 v h) (neg2 b79) (neg2 b32) (neg2 b88) (neg2 b31)
  have b53 : ¬ v 53 := u4x3 h.g2.c516 (neg2 b31) (neg2 b32) (neg2 b52)
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b68 : v 68 := u4x3 h.g7.c1321 b53 b66 (neg2 b79)
  have b80 : ¬ v 80 := u4x3 h.g7.c1322 b53 b66 (neg2 b79)
  have b62 : ¬ v 62 := u3x1 h.g8.c1438 (neg2 b92) b7
  have b26 : v 26 := u4x1 h.g4.c854 b22 (neg2 b67) (neg2 b68)
  have b54 : v 54 := u4x3 (d1595 v h) b50 b62 b80
  exact u4x4 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b52) (neg2 b54)

theorem d2051 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 55 ∨ ¬ v 52 ∨ v 61 ∨ v 22 ∨ ¬ v 24 ∨ v 70 ∨ ¬ v 67 ∨ v 32 ∨ ¬ v 31 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b26 : v 26 := u4x1 h.g4.c854 b22 (neg2 b67) (neg2 b68)
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b54 : ¬ v 54 := u4x3 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b52)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b51 : v 51 := u4x0 h.g7.c1288 b54 b55 b61
  exact u4x4 h.g2.c511 (neg2 b30) (neg2 b31) (neg2 b51) (neg2 b52)

theorem d2052 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 55 ∨ ¬ v 52 ∨ v 60 ∨ v 61 ∨ v 22 ∨ ¬ v 24 ∨ ¬ v 67 ∨ v 35 ∨ v 59 ∨ ¬ v 31 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b56 : v 56 := u4x3 h.g6.c1257 b50 b54 b60
  have b51 : v 51 := u4x0 h.g7.c1288 b54 b55 b61
  have b28 : ¬ v 28 := u4x1 h.g2.c456 (neg2 b24) (neg2 b52) (neg2 b56)
  have b30 : ¬ v 30 := u4x0 h.g2.c511 (neg2 b31) (neg2 b51) (neg2 b52)
  have b26 : v 26 := u4x1 h.g4.c855 b22 (neg2 b67) b28
  have b33 : v 33 := u4x1 h.g5.c960 b30 b59 b35
  exact u4x4 h.g1.c391 (neg2 b24) (neg2 b26) (neg2 b31) (neg2 b33)

theorem d2053 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 52 ∨ v 50 ∨ v 60 ∨ v 61 ∨ v 22 ∨ ¬ v 24 ∨ ¬ v 67 ∨ v 35 ∨ v 59 ∨ ¬ v 31 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b54 : v 54 := u12x0 (d2052 v h) b55 (neg2 b52) b60 b61 b22 (neg2 b24) (neg2 b67) b35 b59 (neg2 b31) b50
  have b26 : ¬ v 26 := u4x1 h.g2.c454 (neg2 b24) (neg2 b52) (neg2 b54)
  have b33 : ¬ v 33 := u4x1 h.g2.c517 (neg2 b31) (neg2 b52) (neg2 b54)
  have b23 : v 23 := u4x0 h.g4.c877 b26 b59 b61
  have b30 : v 30 := u4x0 h.g5.c960 b33 b59 b35
  exact u4x4 h.g1.c385 (neg2 b23) (neg2 b24) (neg2 b30) (neg2 b31)

theorem d2054 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ v 60 ∨ v 61 ∨ v 22 ∨ ¬ v 24 ∨ ¬ v 34 ∨ ¬ v 67 ∨ v 35 ∨ v 59 ∨ ¬ v 31 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b55 : ¬ v 55 := u4x3 h.g2.c518 (neg2 b31) (neg2 b34) (neg2 b52)
  exact u11x11 (d2053 v h) b55 (neg2 b52) b50 b60 b61 b22 (neg2 b24) (neg2 b67) b35 b59 (neg2 b31)

theorem d2055 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 60 ∨ ¬ v 18 ∨ v 22 ∨ v 12 ∨ ¬ v 24 ∨ v 70 ∨ ¬ v 67 ∨ v 59 ∨ ¬ v 31 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b33 : v 33 := u6x0 (d1681 v h) b70 b59 (neg2 b16) (neg2 b15) b60
  have b68 : v 68 := u3x0 (d1870 v h) b12 b8
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  exact u4x4 h.g4.c854 b22 b26 (neg2 b67) (neg2 b68)

theorem d2056 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 18 ∨ v 61 ∨ v 22 ∨ v 12 ∨ ¬ v 34 ∨ v 70 ∨ ¬ v 67 ∨ v 35 ∨ v 75 ∨ ¬ v 47 ∨ v 59 ∨ ¬ v 88 ∨ ¬ v 31 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b52 : ¬ v 52 := u11x0 (d2054 v h) b60 b61 b22 (neg2 b24) (neg2 b34) (neg2 b67) b35 b59 (neg2 b31) b50
  have b79 : ¬ v 79 := u3x1 h.g7.c1411 (neg2 b88) b52
  have b54 : v 54 := u4x1 (d1672 v h) b50 b79 b60
  have b63 : ¬ v 63 := u10x0 (d2055 v h) b60 (neg2 b18) b22 b12 (neg2 b24) b70 (neg2 b67) b59 (neg2 b31)
  have b55 : v 55 := u5x2 (d1990 v h) b52 (neg2 b88) b63 b78
  have b33 : ¬ v 33 := u4x0 h.g3.c523 (neg2 b34) (neg2 b54) (neg2 b55)
  have b30 : v 30 := u4x0 h.g5.c960 b33 b59 b35
  have b5 : ¬ v 5 := u3x1 (d1778 v h) (neg2 b31) (neg2 b30)
  have b23 : ¬ v 23 := u4x0 h.g1.c385 (neg2 b24) (neg2 b30) (neg2 b31)
  have b11 : ¬ v 11 := u3x0 (d1781 v h) (neg2 b30) (neg2 b34)
  have b26 : v 26 := u4x1 h.g4.c877 b23 b59 b61
  have b62 : ¬ v 62 := u3x0 (d1844 v h) b5 b11
  have b45 : ¬ v 45 := u4x2 h.g2.c433 (neg2 b24) (neg2 b26) (neg2 b47)
  have b76 : ¬ v 76 := u8x7 (d1577 v h) b63 (neg2 b26) (neg2 b24) (neg2 b47) b50 b62 b60
  have b77 : ¬ v 77 := u7x0 (d1575 v h) b63 b52 b45 (neg2 b47) (neg2 b54) b78
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d2057 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 43 ∨ ¬ v 88 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b47 : v 47 := u4x0 (d2041 v h) (neg2 b88) (neg2 b31) (neg2 b29)
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b32 : ¬ v 32 := u6x0 (d2050 v h) b35 b43 (neg2 b88) (neg2 b31) (neg2 b29)
  have b67 : v 67 := u4x2 h.g5.c996 b32 b66 b35
  have b70 : ¬ v 70 := u4x2 h.g5.c999 b32 b66 b35
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b12 : ¬ v 12 := u3x1 (d1817 v h) (neg2 b34) (neg2 b29)
  have b22 : ¬ v 22 := u4x0 h.g1.c380 (neg2 b24) (neg2 b29) (neg2 b31)
  have b65 : v 65 := u3x1 (d1861 v h) b12 b6
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  have b18 : v 18 := u4x0 h.g4.c809 b66 (neg2 b64) (neg2 b65)
  have b60 : v 60 := u15x0 (d2056 v h) (neg2 b18) b61 b22 b12 (neg2 b34) b70 (neg2 b67) b35 b75 (neg2 b47) b59 (neg2 b88) (neg2 b31) b50
  have b5 : v 5 := u3x2 h.g7.c1405 (neg2 b88) (neg2 b60)
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b33 : v 33 := u4x1 h.g5.c960 b30 b59 b35
  have b26 : v 26 := u4x1 h.g4.c877 b23 b59 b61
  exact u4x4 h.g1.c391 (neg2 b24) (neg2 b26) (neg2 b31) (neg2 b33)

theorem d2058 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 77 ∨ v 33 ∨ v 45 ∨ v 32 ∨ ¬ v 12 ∨ ¬ v 35 ∨ v 59 ∨ ¬ v 64 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b71 : ¬ v 71 := u4x3 h.g5.c1001 b32 b66 b34
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b61 : v 61 := u4x3 h.g5.c958 b30 b33 b59
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b91 : ¬ v 91 := u3x0 h.g8.c1433 (neg2 b70) b32
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b8 : v 8 := u3x2 h.g8.c1439 (neg2 b92) (neg2 b61)
  have b46 : v 46 := u3x2 h.g8.c1443 (neg2 b92) (neg2 b77)
  have b63 : ¬ v 63 := u5x0 (d1942 v h) (neg2 b64) (neg2 b35) (neg2 b8) (neg2 b29)
  have b48 : ¬ v 48 := u4x3 h.g1.c248 (neg2 b8) (neg2 b12) (neg2 b46)
  exact u4x4 h.g6.c1190 b45 b63 b48 (neg2 b77)

theorem d2059 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 46 ∨ ¬ v 77 ∨ v 45 ∨ ¬ v 12 ∨ ¬ v 35 ∨ ¬ v 64 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b63 : ¬ v 63 := u5x0 (d1942 v h) (neg2 b64) (neg2 b35) (neg2 b8) (neg2 b29)
  have b48 : ¬ v 48 := u4x3 h.g1.c248 (neg2 b8) (neg2 b12) (neg2 b46)
  exact u4x4 h.g6.c1190 b45 b63 b48 (neg2 b77)

theorem d2060 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 92 ∨ v 60 ∨ ¬ v 11 ∨ ¬ v 77 ∨ ¬ v 26 ∨ ¬ v 24 ∨ ¬ v 47 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b46 : v 46 := u3x2 h.g8.c1443 (neg2 b92) (neg2 b77)
  have b45 : ¬ v 45 := u4x2 h.g2.c433 (neg2 b24) (neg2 b26) (neg2 b47)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b48 : v 48 := u4x2 h.g6.c1190 b45 b63 (neg2 b77)
  have b7 : ¬ v 7 := u4x0 h.g0.c122 (neg2 b11) (neg2 b46) (neg2 b48)
  have b62 : ¬ v 62 := u3x1 h.g8.c1438 (neg2 b92) b7
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  have b52 : ¬ v 52 := u4x2 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b54)
  exact u7x7 (d1575 v h) (neg2 b77) b63 b52 b45 (neg2 b47) (neg2 b54) b78

theorem d2061 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 30 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  exact u4x4 h.g1.c295 (neg2 b15) (neg2 b16) (neg2 b29) (neg2 b30)

theorem d2062 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 63 ∨ v 60 ∨ ¬ v 77 ∨ v 45 ∨ ¬ v 47 ∨ ¬ v 88 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b79 : ¬ v 79 := u3x1 h.g7.c1411 (neg2 b88) b52
  have b54 : ¬ v 54 := u7x5 (d1575 v h) (neg2 b77) b63 b52 b45 (neg2 b47) b78
  exact u4x4 (d1672 v h) b50 b54 b79 b60

theorem d2063 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 24 ∨ v 32 ∨ v 43 ∨ ¬ v 88 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b35 : v 35 := u5x0 (d2057 v h) b43 (neg2 b88) (neg2 b31) (neg2 b29)
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b47 : v 47 := u4x0 (d2041 v h) (neg2 b88) (neg2 b31) (neg2 b29)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b45 : ¬ v 45 := u4x2 h.g2.c433 (neg2 b24) (neg2 b26) (neg2 b47)
  have b33 : ¬ v 33 := u4x3 h.g1.c391 (neg2 b24) (neg2 b26) (neg2 b31)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b30 : v 30 := u10x0 (d2058 v h) (neg2 b77) b33 b45 b32 (neg2 b12) (neg2 b35) b59 (neg2 b64) (neg2 b29)
  have b13 : ¬ v 13 := u3x0 (d1782 v h) (neg2 b30) (neg2 b35)
  have b5 : ¬ v 5 := u3x1 (d1778 v h) (neg2 b31) (neg2 b30)
  have b60 : ¬ v 60 := u3x2 (d1842 v h) b5 b13
  have b63 : ¬ v 63 := u3x0 (d2061 v h) (neg2 b30) (neg2 b29)
  have b52 : v 52 := u8x0 (d2062 v h) b63 b60 (neg2 b77) b45 (neg2 b47) (neg2 b88) b50
  have b56 : ¬ v 56 := u4x3 h.g2.c519 (neg2 b31) (neg2 b35) (neg2 b52)
  have b54 : ¬ v 54 := u4x3 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b52)
  exact u4x4 h.g6.c1257 b50 b54 b60 b56

theorem d2064 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 32 ∨ v 43 ∨ ¬ v 88 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b35 : v 35 := u5x0 (d2057 v h) b43 (neg2 b88) (neg2 b31) (neg2 b29)
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b68 : v 68 := u4x3 h.g5.c1000 b32 b66 b34
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b22 : ¬ v 22 := u4x0 h.g1.c380 (neg2 b24) (neg2 b29) (neg2 b31)
  have b26 : ¬ v 26 := u7x0 (d2063 v h) (neg2 b24) b32 b43 (neg2 b88) (neg2 b31) (neg2 b29)
  have b60 : v 60 := u4x2 h.g4.c851 b22 b26 (neg2 b68)
  have b23 : v 23 := u4x0 h.g4.c878 b26 b59 (neg2 b68)
  have b5 : v 5 := u3x2 h.g7.c1405 (neg2 b88) (neg2 b60)
  exact u3x3 (d1772 v h) (neg2 b23) (neg2 b5) (neg2 b24)

theorem d2065 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 67 ∨ ¬ v 12 ∨ ¬ v 35 ∨ v 75 ∨ ¬ v 88 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b8 : v 8 := u3x2 (d1866 v h) b67 b14
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b46 : v 46 := u4x0 h.g6.c1211 b66 b67 (neg2 b77)
  exact u8x8 (d2059 v h) (neg2 b8) (neg2 b46) (neg2 b77) b45 (neg2 b12) (neg2 b35) (neg2 b64) (neg2 b29)

theorem d2066 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 46 ∨ ¬ v 45 ∨ v 22 ∨ ¬ v 27 ∨ ¬ v 68 ∨ ¬ v 35 ∨ v 59 ∨ ¬ v 88 ∨ ¬ v 31 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : v 60 := u4x2 h.g4.c851 b22 b26 (neg2 b68)
  have b23 : v 23 := u4x0 h.g4.c878 b26 b59 (neg2 b68)
  have b5 : v 5 := u3x2 h.g7.c1405 (neg2 b88) (neg2 b60)
  have b11 : ¬ v 11 := u3x1 (d1775 v h) (neg2 b27) (neg2 b23)
  have b13 : ¬ v 13 := u4x1 h.g0.c78 (neg2 b5) (neg2 b31) (neg2 b35)
  have b7 : ¬ v 7 := u4x1 h.g0.c117 (neg2 b5) (neg2 b45) (neg2 b46)
  exact u3x3 (d1854 v h) b7 b11 b13

theorem d2067 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 46 ∨ ¬ v 45 ∨ v 67 ∨ ¬ v 35 ∨ ¬ v 31 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b13 : ¬ v 13 := u4x1 h.g0.c78 (neg2 b5) (neg2 b31) (neg2 b35)
  have b7 : ¬ v 7 := u4x1 h.g0.c117 (neg2 b5) (neg2 b45) (neg2 b46)
  exact u3x3 (d1848 v h) b13 b67 b7

theorem d2068 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 5 ∨ ¬ v 8 ∨ v 67 ∨ ¬ v 12 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x2 (d1848 v h) b13 b67
  have b11 : v 11 := u3x1 (d1845 v h) b5 b13
  exact u4x4 h.g0.c17 (neg2 b7) (neg2 b11) (neg2 b8) (neg2 b12)

theorem d2069 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 13 ∨ v 60 ∨ v 5 ∨ ¬ v 46 ∨ v 63 ∨ ¬ v 92 ∨ ¬ v 8 ∨ v 75 ∨ ¬ v 47 ∨ ¬ v 64 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b65 : v 65 := u7x0 (d1541 v h) b63 b5 (neg2 b7) (neg2 b8) b75 (neg2 b92)
  have b18 : v 18 := u4x0 h.g4.c809 b66 (neg2 b64) (neg2 b65)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b19 : ¬ v 19 := u4x1 h.g1.c352 (neg2 b18) (neg2 b46) (neg2 b47)
  have b21 : ¬ v 21 := u4x3 h.g0.c39 (neg2 b7) (neg2 b13) (neg2 b18)
  exact u4x4 h.g4.c771 b15 b19 b60 b21

theorem d2070 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 43 ∨ ¬ v 88 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b35 : v 35 := u5x0 (d2057 v h) b43 (neg2 b88) (neg2 b31) (neg2 b29)
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b47 : v 47 := u4x0 (d2041 v h) (neg2 b88) (neg2 b31) (neg2 b29)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b68 : v 68 := u4x3 h.g5.c1000 b32 b66 b34
  have b24 : ¬ v 24 := u6x0 (d2064 v h) b32 b43 (neg2 b88) (neg2 b31) (neg2 b29)
  have b67 : ¬ v 67 := u3x1 h.g7.c1407 (neg2 b88) b24
  have b91 : ¬ v 91 := u2x0 h.g8.c1429 b67
  have b8 : v 8 := u3x2 (d1866 v h) b67 b14
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b63 : ¬ v 63 := u5x0 (d1942 v h) (neg2 b64) (neg2 b35) (neg2 b8) (neg2 b29)
  have b27 : v 27 := u4x2 h.g4.c893 b24 b63 (neg2 b68)
  have b22 : ¬ v 22 := u3x1 (d1811 v h) (neg2 b27) (neg2 b12)
  have b45 : v 45 := u7x0 (d2065 v h) b67 (neg2 b12) (neg2 b35) b75 (neg2 b88) (neg2 b29)
  have b49 : ¬ v 49 := u4x3 h.g2.c498 (neg2 b31) (neg2 b35) (neg2 b45)
  have b46 : v 46 := u4x0 h.g6.c1212 b66 b67 b49
  have b26 : v 26 := u10x0 (d2066 v h) (neg2 b46) (neg2 b45) b22 (neg2 b27) (neg2 b68) (neg2 b35) b59 (neg2 b88) (neg2 b31)
  have b5 : ¬ v 5 := u6x0 (d2067 v h) (neg2 b46) (neg2 b45) b67 (neg2 b35) (neg2 b31)
  have b60 : ¬ v 60 := u3x1 h.g7.c1405 (neg2 b88) b5
  have b13 : v 13 := u5x0 (d2068 v h) b5 (neg2 b8) b67 (neg2 b12)
  have b7 : ¬ v 7 := u12x0 (d2069 v h) (neg2 b13) b60 b5 (neg2 b46) b63 (neg2 b92) (neg2 b8) b75 (neg2 b47) (neg2 b64) b66
  have b62 : ¬ v 62 := u3x1 (d1847 v h) b67 b7
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  have b52 : ¬ v 52 := u4x2 h.g3.c580 (neg2 b45) (neg2 b47) (neg2 b54)
  have b55 : ¬ v 55 := u4x3 h.g2.c460 (neg2 b26) (neg2 b27) (neg2 b54)
  exact u5x5 (d1990 v h) b52 (neg2 b88) b55 b63 b78

theorem d2071 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 60 ∨ ¬ v 46 ∨ ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 47 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b15 : ¬ v 15 := u4x0 h.g1.c297 (neg2 b18) (neg2 b29) (neg2 b32)
  have b19 : ¬ v 19 := u4x1 h.g1.c352 (neg2 b18) (neg2 b46) (neg2 b47)
  have b21 : ¬ v 21 := u4x1 h.g1.c312 (neg2 b18) (neg2 b32) (neg2 b35)
  exact u4x4 h.g4.c771 b15 b19 b60 b21

theorem d2072 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 77 ∨ ¬ v 46 ∨ ¬ v 26 ∨ ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 47 ∨ ¬ v 88 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b8 : ¬ v 8 := u3x0 (d1815 v h) (neg2 b32) (neg2 b29)
  have b67 : v 67 := u3x0 (d1866 v h) b14 b8
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b60 : ¬ v 60 := u3x1 h.g7.c1405 (neg2 b88) b5
  have b18 : ¬ v 18 := u7x0 (d2071 v h) b60 (neg2 b46) (neg2 b32) (neg2 b35) (neg2 b47) (neg2 b29)
  have b91 : ¬ v 91 := u3x0 h.g8.c1432 (neg2 b64) b18
  have b65 : ¬ v 65 := u4x3 h.g4.c809 b18 b66 (neg2 b64)
  have b21 : v 21 := u4x3 h.g4.c810 b18 b66 (neg2 b64)
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b11 : v 11 := u3x1 (d1843 v h) b5 b65
  have b15 : ¬ v 15 := u4x0 h.g1.c300 (neg2 b21) (neg2 b29) (neg2 b35)
  have b63 : v 63 := u9x0 (d2060 v h) (neg2 b92) b60 (neg2 b11) (neg2 b77) (neg2 b26) (neg2 b24) (neg2 b47) b50
  exact u2x2 (d1873 v h) (neg2 b63) b15

theorem d2073 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 88 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u4x0 (d2041 v h) (neg2 b88) (neg2 b31) (neg2 b29)
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b35 : v 35 := u5x0 (d2057 v h) b43 (neg2 b88) (neg2 b31) (neg2 b29)
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b32 : v 32 := u5x0 (d2070 v h) b43 (neg2 b88) (neg2 b31) (neg2 b29)
  have b8 : ¬ v 8 := u3x0 (d1815 v h) (neg2 b32) (neg2 b29)
  have b67 : v 67 := u3x0 (d1866 v h) b14 b8
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b22 : ¬ v 22 := u4x0 h.g1.c380 (neg2 b24) (neg2 b29) (neg2 b31)
  have b28 : ¬ v 28 := u4x1 h.g1.c393 (neg2 b24) (neg2 b31) (neg2 b35)
  have b26 : v 26 := u4x1 h.g4.c855 b22 (neg2 b67) b28
  have b45 : ¬ v 45 := u4x2 h.g2.c433 (neg2 b24) (neg2 b26) (neg2 b47)
  have b33 : ¬ v 33 := u4x3 h.g1.c391 (neg2 b24) (neg2 b26) (neg2 b31)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b46 : v 46 := u7x0 (d2048 v h) b45 (neg2 b32) b43 (neg2 b88) (neg2 b31) (neg2 b29)
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b5 : v 5 := u9x0 (d2072 v h) (neg2 b77) (neg2 b46) (neg2 b26) (neg2 b32) (neg2 b35) (neg2 b47) (neg2 b88) (neg2 b29)
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  have b7 : ¬ v 7 := u4x1 h.g0.c75 (neg2 b5) (neg2 b31) (neg2 b32)
  have b13 : ¬ v 13 := u4x1 h.g0.c78 (neg2 b5) (neg2 b31) (neg2 b35)
  have b61 : v 61 := u4x3 h.g5.c958 b30 b33 b59
  have b60 : ¬ v 60 := u4x2 h.g3.c648 b7 b66 b13
  have b92 : ¬ v 92 := u3x0 h.g8.c1439 (neg2 b61) b8
  have b18 : ¬ v 18 := u7x0 (d2071 v h) b60 (neg2 b46) (neg2 b32) (neg2 b35) (neg2 b47) (neg2 b29)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  exact u3x3 h.g8.c1432 (neg2 b91) (neg2 b64) b18

theorem d2074 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 76 ∨ v 45 ∨ v 33 ∨ ¬ v 43 ∨ v 59 ∨ ¬ v 64 ∨ v 6 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b49 : ¬ v 49 := u4x3 h.g2.c489 (neg2 b29) (neg2 b35) (neg2 b43)
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b48 : ¬ v 48 := u3x0 (d1829 v h) (neg2 b43) (neg2 b12)
  have b75 : ¬ v 75 := u4x1 h.g6.c1200 b45 b48 b49
  have b63 : v 63 := u4x1 h.g6.c1191 b45 b48 b49
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b30 : ¬ v 30 := u3x1 (d2061 v h) (neg2 b63) (neg2 b29)
  have b32 : ¬ v 32 := u4x1 h.g2.c486 (neg2 b29) (neg2 b43) (neg2 b46)
  exact u10x10 (d2058 v h) b30 (neg2 b77) b33 b45 b32 (neg2 b12) (neg2 b35) b59 (neg2 b64) (neg2 b29)

theorem d2075 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b47 : v 47 := u4x0 (d2041 v h) (neg2 b88) (neg2 b31) (neg2 b29)
  have b43 : v 43 := u4x0 (d2073 v h) (neg2 b88) (neg2 b31) (neg2 b29)
  have b33 : ¬ v 33 := u4x1 h.g2.c487 (neg2 b29) (neg2 b43) (neg2 b47)
  have b45 : ¬ v 45 := u4x3 h.g2.c485 (neg2 b29) (neg2 b31) (neg2 b43)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b35 : ¬ v 35 := u9x0 (d2074 v h) b76 b45 b33 (neg2 b43) b59 (neg2 b64) b6 (neg2 b29)
  have b30 : v 30 := u4x0 h.g5.c960 b33 b59 b35
  have b75 : ¬ v 75 := u3x0 (d1712 v h) (neg2 b30) (neg2 b29)
  have b5 : ¬ v 5 := u3x1 (d1778 v h) (neg2 b31) (neg2 b30)
  have b63 : ¬ v 63 := u3x0 (d2061 v h) (neg2 b30) (neg2 b29)
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b60 : ¬ v 60 := u3x1 h.g7.c1405 (neg2 b88) b5
  have b52 : v 52 := u8x0 (d2062 v h) b63 b60 (neg2 b77) b45 (neg2 b47) (neg2 b88) b50
  have b48 : v 48 := u4x2 h.g6.c1190 b45 b63 (neg2 b77)
  have b51 : ¬ v 51 := u4x2 h.g2.c511 (neg2 b30) (neg2 b31) (neg2 b52)
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b34 : ¬ v 34 := u4x1 h.g2.c488 (neg2 b29) (neg2 b43) (neg2 b48)
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  have b32 : v 32 := u4x0 h.g5.c1002 b66 b34 b35
  have b54 : v 54 := u4x1 h.g6.c1282 b51 b59 b61
  have b67 : v 67 := u4x2 (d2039 v h) (neg2 b32) (neg2 b43) (neg2 b29)
  have b55 : ¬ v 55 := u4x3 h.g3.c586 (neg2 b47) (neg2 b48) (neg2 b54)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b22 : v 22 := u11x5 (d2053 v h) b55 (neg2 b52) b50 b60 b61 (neg2 b24) (neg2 b67) b35 b59 (neg2 b31)
  exact u4x4 h.g1.c380 (neg2 b22) (neg2 b24) (neg2 b29) (neg2 b31)

theorem d2076 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 26 ∨ ¬ v 30 ∨ v 59 ∨ ¬ v 24 ∨ v 61 ∨ ¬ v 31 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b51 : ¬ v 51 := u4x2 h.g2.c511 (neg2 b30) (neg2 b31) (neg2 b52)
  have b54 : ¬ v 54 := u4x3 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b52)
  exact u4x4 h.g6.c1282 b51 b54 b59 b61

theorem d2077 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 63 ∨ ¬ v 67 ∨ v 46 ∨ ¬ v 47 ∨ ¬ v 43 ∨ v 45 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b33 : ¬ v 33 := u4x1 h.g2.c487 (neg2 b29) (neg2 b43) (neg2 b47)
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : ¬ v 88 := u3x0 (d2075 v h) (neg2 b31) (neg2 b29)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b49 : v 49 := u5x2 (d2007 v h) b45 b75 (neg2 b89) b63
  have b68 : v 68 := u4x3 h.g6.c1213 b46 b66 (neg2 b76)
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b59 : ¬ v 59 := u4x2 h.g3.c702 b6 b63 b14
  have b22 : ¬ v 22 := u4x0 h.g1.c380 (neg2 b24) (neg2 b29) (neg2 b31)
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b26 : v 26 := u4x1 h.g4.c854 b22 (neg2 b67) (neg2 b68)
  have b5 : ¬ v 5 := u3x1 (d1778 v h) (neg2 b31) (neg2 b30)
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b52 : ¬ v 52 := u7x0 (d2076 v h) (neg2 b26) (neg2 b30) b59 (neg2 b24) b61 (neg2 b31)
  have b80 : ¬ v 80 := u3x1 h.g7.c1419 (neg2 b89) b52
  have b56 : v 56 := u5x1 (d2004 v h) b52 (neg2 b89) b63 b78
  have b54 : v 54 := u4x3 (d1595 v h) b50 b62 b80
  exact u4x4 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b54) (neg2 b56)

theorem d2078 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 47 ∨ ¬ v 43 ∨ v 35 ∨ v 45 ∨ v 6 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b10 : ¬ v 10 := u3x0 (d1828 v h) (neg2 b43) (neg2 b47)
  have b33 : ¬ v 33 := u4x1 h.g2.c487 (neg2 b29) (neg2 b43) (neg2 b47)
  have b30 : ¬ v 30 := u3x1 (d1712 v h) (neg2 b75) (neg2 b29)
  have b59 : v 59 := u4x2 h.g5.c960 b30 b33 b35
  have b34 : v 34 := u4x2 h.g5.c966 b30 b33 b35
  have b14 : v 14 := u4x3 h.g4.c720 b6 b10 (neg2 b59)
  have b48 : ¬ v 48 := u4x3 h.g2.c488 (neg2 b29) (neg2 b34) (neg2 b43)
  have b49 : ¬ v 49 := u3x1 (d1830 v h) (neg2 b43) (neg2 b14)
  exact u4x4 h.g6.c1200 b45 (neg2 b75) b48 b49

theorem d2079 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 76 ∨ ¬ v 18 ∨ ¬ v 43 ∨ v 45 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b63 : v 63 := u4x1 h.g6.c1188 b45 (neg2 b76) b49
  have b46 : v 46 := u4x0 h.g6.c1215 b66 (neg2 b76) b49
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  exact u4x4 h.g1.c339 (neg2 b15) (neg2 b18) (neg2 b43) (neg2 b46)

theorem d2080 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 18 ∨ ¬ v 43 ∨ v 35 ∨ v 45 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : ¬ v 88 := u3x0 (d2075 v h) (neg2 b31) (neg2 b29)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b33 : ¬ v 33 := u4x1 h.g2.c487 (neg2 b29) (neg2 b43) (neg2 b47)
  have b75 : ¬ v 75 := u7x0 (d2078 v h) (neg2 b47) (neg2 b43) b35 b45 b6 (neg2 b29)
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b49 : v 49 := u6x0 (d2079 v h) (neg2 b76) (neg2 b18) (neg2 b43) b45 b66
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b32 : v 32 := u4x0 h.g5.c1002 b66 b34 b35
  have b63 : ¬ v 63 := u3x0 (d2061 v h) (neg2 b30) (neg2 b29)
  have b46 : ¬ v 46 := u4x3 h.g2.c486 (neg2 b29) (neg2 b32) (neg2 b43)
  have b67 : v 67 := u4x2 (d2039 v h) (neg2 b32) (neg2 b43) (neg2 b29)
  exact u9x9 (d2077 v h) b75 b63 (neg2 b67) b46 (neg2 b47) (neg2 b43) b45 (neg2 b31) (neg2 b29)

theorem d2081 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 67 ∨ v 47 ∨ ¬ v 43 ∨ v 35 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : ¬ v 88 := u3x0 (d2075 v h) (neg2 b31) (neg2 b29)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  have b68 : v 68 := u6x3 (d2037 v h) (neg2 b12) (neg2 b43) b35 b47 (neg2 b29)
  have b44 : v 44 := u4x0 h.g6.c1174 b47 b59 b61
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b30 : ¬ v 30 := u4x1 h.g2.c484 (neg2 b29) (neg2 b43) (neg2 b44)
  have b22 : ¬ v 22 := u4x0 h.g1.c380 (neg2 b24) (neg2 b29) (neg2 b31)
  have b33 : v 33 := u4x1 h.g5.c960 b30 b59 b35
  have b26 : v 26 := u4x1 h.g4.c854 b22 (neg2 b67) (neg2 b68)
  exact u4x4 h.g1.c391 (neg2 b24) (neg2 b26) (neg2 b31) (neg2 b33)

theorem d2082 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 43 ∨ v 35 ∨ v 45 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : ¬ v 88 := u3x0 (d2075 v h) (neg2 b31) (neg2 b29)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b18 : v 18 := u4x0 h.g4.c809 b66 (neg2 b64) (neg2 b65)
  have b47 : ¬ v 47 := u7x0 (d2080 v h) (neg2 b18) (neg2 b43) b35 b45 (neg2 b31) (neg2 b29)
  have b67 : v 67 := u6x1 (d2040 v h) (neg2 b43) b45 b47 b6 (neg2 b29)
  have b14 : v 14 := u7x0 (d2081 v h) (neg2 b67) b47 (neg2 b43) b35 (neg2 b31) (neg2 b29)
  have b49 : ¬ v 49 := u3x1 (d1830 v h) (neg2 b43) (neg2 b14)
  have b48 : v 48 := u4x2 h.g6.c1209 b45 b47 b49
  have b34 : ¬ v 34 := u4x1 h.g2.c488 (neg2 b29) (neg2 b43) (neg2 b48)
  have b32 : v 32 := u4x0 h.g5.c1002 b66 b34 b35
  have b15 : ¬ v 15 := u4x0 h.g1.c297 (neg2 b18) (neg2 b29) (neg2 b32)
  have b19 : v 19 := u4x1 h.g4.c773 b15 (neg2 b64) (neg2 b65)
  have b76 : ¬ v 76 := u4x2 h.g6.c1206 b45 b47 b49
  have b33 : ¬ v 33 := u4x3 h.g1.c310 (neg2 b18) (neg2 b19) (neg2 b32)
  have b75 : v 75 := u3x0 h.g8.c1447 b76 b77
  have b30 : v 30 := u4x0 h.g5.c964 b33 b34 b61
  exact u3x3 (d1712 v h) (neg2 b75) (neg2 b30) (neg2 b29)

theorem d2083 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 35 ∨ v 45 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : ¬ v 88 := u3x0 (d2075 v h) (neg2 b31) (neg2 b29)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b64 : ¬ v 64 := u6x0 (d2082 v h) (neg2 b43) b35 b45 (neg2 b31) (neg2 b29)
  have b14 : v 14 := u3x0 (d1857 v h) b64 b6
  have b49 : ¬ v 49 := u3x1 (d1830 v h) (neg2 b43) (neg2 b14)
  have b63 : v 63 := u4x1 h.g6.c1185 b45 b64 b49
  have b47 : v 47 := u4x1 h.g6.c1203 b45 b64 b49
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b30 : ¬ v 30 := u3x1 (d2061 v h) (neg2 b63) (neg2 b29)
  have b33 : ¬ v 33 := u4x1 h.g2.c487 (neg2 b29) (neg2 b43) (neg2 b47)
  have b18 : ¬ v 18 := u7x1 (d2080 v h) (neg2 b47) (neg2 b43) b35 b45 (neg2 b31) (neg2 b29)
  have b34 : v 34 := u4x2 h.g5.c964 b30 b33 b61
  have b20 : v 20 := u4x2 h.g4.c812 b18 b66 (neg2 b65)
  exact u4x4 h.g1.c299 (neg2 b15) (neg2 b20) (neg2 b29) (neg2 b34)

theorem d2084 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 30 ∨ ¬ v 91 ∨ ¬ v 20 ∨ ¬ v 14 ∨ ¬ v 76 ∨ v 45 ∨ v 61 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b34 : v 34 := u4x2 h.g5.c964 b30 b33 b61
  have b59 : v 59 := u4x2 h.g5.c958 b30 b33 b61
  have b15 : ¬ v 15 := u4x0 h.g1.c299 (neg2 b20) (neg2 b29) (neg2 b34)
  have b8 : v 8 := u3x2 h.g8.c1431 (neg2 b91) (neg2 b59)
  have b63 : ¬ v 63 := u2x0 (d1873 v h) b15
  have b49 : ¬ v 49 := u4x3 h.g1.c249 (neg2 b8) (neg2 b14) (neg2 b46)
  exact u4x4 h.g6.c1188 b45 b63 (neg2 b76) b49

theorem d2085 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 33 ∨ ¬ v 46 ∨ ¬ v 20 ∨ v 64 ∨ ¬ v 76 ∨ v 43 ∨ v 35 ∨ v 45 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b47 : v 47 := u4x1 h.g6.c1152 b43 (neg2 b76) b49
  have b63 : v 63 := u4x1 h.g6.c1185 b45 b64 b49
  have b32 : ¬ v 32 := u4x0 h.g2.c499 (neg2 b33) (neg2 b46) (neg2 b47)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  exact u4x4 h.g1.c299 (neg2 b15) (neg2 b20) (neg2 b29) (neg2 b34)

theorem d2086 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 8 ∨ ¬ v 33 ∨ v 18 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : ¬ v 88 := u3x0 (d2075 v h) (neg2 b31) (neg2 b29)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b67 : v 67 := u4x2 h.g4.c806 b18 b66 (neg2 b65)
  have b20 : v 20 := u4x2 h.g4.c812 b18 b66 (neg2 b65)
  have b64 : ¬ v 64 := u4x2 h.g4.c809 b18 b66 (neg2 b65)
  have b12 : ¬ v 12 := u3x1 (d1817 v h) (neg2 b34) (neg2 b29)
  have b15 : ¬ v 15 := u4x0 h.g1.c299 (neg2 b20) (neg2 b29) (neg2 b34)
  have b68 : v 68 := u3x0 (d1870 v h) b12 b8
  have b63 : ¬ v 63 := u2x0 (d1873 v h) b15
  have b24 : v 24 := u4x0 h.g4.c887 b63 b64 (neg2 b68)
  have b22 : ¬ v 22 := u4x0 h.g1.c380 (neg2 b24) (neg2 b29) (neg2 b31)
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  exact u4x4 h.g4.c854 b22 b26 (neg2 b67) (neg2 b68)

theorem d2088 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 5 ∨ v 59 ∨ ¬ v 33 ∨ v 61 ∨ ¬ v 31 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  exact u4x4 h.g4.c877 b23 b26 b59 b61

theorem d2089 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 63 ∨ ¬ v 49 ∨ ¬ v 46 ∨ ¬ v 91 ∨ ¬ v 89 ∨ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b80 : ¬ v 80 := u3x1 h.g7.c1419 (neg2 b89) b52
  have b56 : v 56 := u5x1 (d2004 v h) b52 (neg2 b89) b63 b78
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b53 : ¬ v 53 := u4x2 h.g3.c585 (neg2 b46) (neg2 b49) (neg2 b56)
  exact u3x3 h.g8.c1436 (neg2 b91) (neg2 b79) b53

theorem d2090 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 18 ∨ ¬ v 14 ∨ v 35 ∨ v 45 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : ¬ v 88 := u3x0 (d2075 v h) (neg2 b31) (neg2 b29)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b43 : ¬ v 43 := u5x0 (d2083 v h) b35 b45 (neg2 b31) (neg2 b29)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b92 : ¬ v 92 := u3x0 h.g8.c1440 (neg2 b65) b18
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b20 : v 20 := u4x2 h.g4.c812 b18 b66 (neg2 b65)
  have b64 : ¬ v 64 := u4x2 h.g4.c809 b18 b66 (neg2 b65)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b49 : v 49 := u10x0 (d2085 v h) (neg2 b33) (neg2 b46) (neg2 b20) b64 (neg2 b76) b43 b35 b45 (neg2 b29)
  have b8 : ¬ v 8 := u4x0 h.g1.c249 (neg2 b14) (neg2 b46) (neg2 b49)
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b34 : ¬ v 34 := u6x0 (d2086 v h) b8 (neg2 b33) b18 (neg2 b31) (neg2 b29)
  have b32 : v 32 := u4x0 h.g5.c1002 b66 b34 b35
  have b47 : ¬ v 47 := u4x3 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b46)
  have b62 : v 62 := u4x3 (d1645 v h) b43 b47 b77
  have b44 : v 44 := u4x0 h.g6.c1177 b47 (neg2 b76) b61
  have b5 : v 5 := u3x0 (d1838 v h) (neg2 b62) b64
  have b13 : ¬ v 13 := u3x1 (d1794 v h) (neg2 b44) (neg2 b49)
  have b7 : ¬ v 7 := u3x1 (d1791 v h) (neg2 b44) (neg2 b46)
  have b11 : v 11 := u3x1 (d1854 v h) b7 b13
  have b16 : ¬ v 16 := u3x2 (d1769 v h) (neg2 b20) (neg2 b11)
  have b63 : ¬ v 63 := u2x0 (d1879 v h) b16
  have b52 : v 52 := u7x0 (d2089 v h) b63 (neg2 b49) (neg2 b46) (neg2 b91) (neg2 b89) b78
  have b51 : ¬ v 51 := u3x2 (d1796 v h) (neg2 b5) (neg2 b52)
  have b54 : ¬ v 54 := u4x3 h.g2.c517 (neg2 b31) (neg2 b33) (neg2 b52)
  exact u4x4 h.g6.c1282 b51 b54 b59 b61

theorem d2091 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 14 ∨ v 35 ∨ v 45 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : ¬ v 88 := u3x0 (d2075 v h) (neg2 b31) (neg2 b29)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b43 : ¬ v 43 := u5x0 (d2083 v h) b35 b45 (neg2 b31) (neg2 b29)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b64 : ¬ v 64 := u4x2 h.g4.c809 b18 b66 (neg2 b65)
  have b20 : v 20 := u4x2 h.g4.c812 b18 b66 (neg2 b65)
  have b92 : ¬ v 92 := u3x0 h.g8.c1440 (neg2 b65) b18
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b33 : ¬ v 33 := u7x0 (d2090 v h) b18 (neg2 b14) b35 b45 (neg2 b31) (neg2 b29)
  have b30 : v 30 := u9x1 (d2084 v h) b33 (neg2 b91) (neg2 b20) (neg2 b14) (neg2 b76) b45 b61 (neg2 b29)
  have b5 : ¬ v 5 := u3x1 (d1778 v h) (neg2 b31) (neg2 b30)
  have b63 : ¬ v 63 := u3x0 (d2061 v h) (neg2 b30) (neg2 b29)
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b13 : v 13 := u3x0 (d1839 v h) b5 b64
  have b49 : v 49 := u4x3 h.g6.c1188 b45 b63 (neg2 b76)
  have b52 : v 52 := u7x0 (d2089 v h) b63 (neg2 b49) (neg2 b46) (neg2 b91) (neg2 b89) b78
  have b47 : v 47 := u4x1 h.g6.c1150 b43 (neg2 b76) b62
  have b7 : ¬ v 7 := u4x0 h.g0.c123 (neg2 b13) (neg2 b46) (neg2 b49)
  have b8 : ¬ v 8 := u4x0 h.g1.c249 (neg2 b14) (neg2 b46) (neg2 b49)
  have b51 : ¬ v 51 := u4x2 h.g2.c511 (neg2 b30) (neg2 b31) (neg2 b52)
  have b60 : ¬ v 60 := u3x1 h.g8.c1430 (neg2 b91) b7
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b54 : v 54 := u4x1 h.g6.c1282 b51 b59 b61
  have b53 : ¬ v 53 := u4x2 h.g3.c583 (neg2 b46) (neg2 b47) (neg2 b54)
  have b56 : ¬ v 56 := u4x3 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b54)
  have b55 : v 55 := u4x2 h.g7.c1326 b53 b66 b56
  have b19 : ¬ v 19 := u4x0 h.g1.c376 (neg2 b20) (neg2 b54) (neg2 b55)
  have b16 : v 16 := u4x0 h.g4.c797 b19 b59 (neg2 b65)
  have b15 : v 15 := u4x0 h.g4.c770 b19 b60 (neg2 b65)
  exact u4x4 h.g1.c295 (neg2 b15) (neg2 b16) (neg2 b29) (neg2 b30)

theorem d2094 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 92 ∨ ¬ v 20 ∨ v 33 ∨ ¬ v 18 ∨ v 35 ∨ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b34 : v 34 := u4x2 h.g5.c964 b30 b33 b61
  have b70 : ¬ v 70 := u4x2 h.g5.c963 b30 b33 b35
  have b32 : ¬ v 32 := u4x2 h.g1.c311 (neg2 b18) (neg2 b20) (neg2 b34)
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  exact u3x3 h.g8.c1441 (neg2 b92) (neg2 b71) b32

theorem d2095 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ v 70 ∨ ¬ v 67 ∨ v 32 ∨ ¬ v 34 ∨ v 22 ∨ ¬ v 24 ∨ ¬ v 92 ∨ v 61 ∨ ¬ v 31 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b55 : ¬ v 55 := u4x3 h.g2.c518 (neg2 b31) (neg2 b34) (neg2 b52)
  exact u10x10 (d2051 v h) (neg2 b92) b55 (neg2 b52) b61 b22 (neg2 b24) b70 (neg2 b67) b32 (neg2 b31)

theorem d2096 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 47 ∨ v 62 ∨ ¬ v 89 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b80 : ¬ v 80 := u3x1 h.g7.c1419 (neg2 b89) b52
  have b56 : v 56 := u5x1 (d2004 v h) b52 (neg2 b89) b63 b78
  have b54 : v 54 := u4x3 (d1595 v h) b50 b62 b80
  exact u4x4 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b54) (neg2 b56)

theorem d2100 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 92 ∨ ¬ v 18 ∨ ¬ v 14 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b32 : ¬ v 32 := u4x3 h.g1.c297 (neg2 b15) (neg2 b18) (neg2 b29)
  have b70 : ¬ v 70 := u6x1 (d1658 v h) (neg2 b29) (neg2 b14) (neg2 b18) b66 (neg2 b15)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d2101 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 92 ∨ ¬ v 76 ∨ v 43 ∨ v 35 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : ¬ v 88 := u3x0 (d2075 v h) (neg2 b31) (neg2 b29)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b22 : ¬ v 22 := u4x0 h.g1.c380 (neg2 b24) (neg2 b29) (neg2 b31)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b67 : v 67 := u4x2 h.g5.c996 b32 b66 b35
  have b70 : ¬ v 70 := u4x2 h.g5.c999 b32 b66 b35
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b52 : ¬ v 52 := u10x0 (d2095 v h) b70 (neg2 b67) b32 (neg2 b34) b22 (neg2 b24) (neg2 b92) b61 (neg2 b31)
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b5 : ¬ v 5 := u3x1 (d1778 v h) (neg2 b31) (neg2 b30)
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b47 : v 47 := u4x1 h.g6.c1150 b43 (neg2 b76) b62
  exact u7x7 (d2096 v h) b52 (neg2 b49) b63 (neg2 b47) b62 (neg2 b89) b50

theorem d2102 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 32 ∨ ¬ v 49 ∨ v 63 ∨ ¬ v 92 ∨ ¬ v 76 ∨ v 43 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : ¬ v 88 := u3x0 (d2075 v h) (neg2 b31) (neg2 b29)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b47 : v 47 := u4x1 h.g6.c1150 b43 (neg2 b76) b62
  have b52 : v 52 := u7x0 (d2096 v h) (neg2 b49) b63 (neg2 b47) b62 (neg2 b89) b50
  have b53 : ¬ v 53 := u4x3 h.g2.c516 (neg2 b31) (neg2 b32) (neg2 b52)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b54 : v 54 := u4x3 (d1595 v h) b50 b62 b80
  have b56 : v 56 := u4x3 h.g7.c1323 b53 b66 (neg2 b79)
  exact u4x4 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b54) (neg2 b56)

theorem d2103 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 14 ∨ v 35 ∨ v 45 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : v 18 := u6x0 (d2091 v h) (neg2 b14) b35 b45 (neg2 b31) (neg2 b29)
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : ¬ v 88 := u3x0 (d2075 v h) (neg2 b31) (neg2 b29)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b43 : ¬ v 43 := u5x0 (d2083 v h) b35 b45 (neg2 b31) (neg2 b29)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b63 : ¬ v 63 := u5x0 (d2100 v h) (neg2 b92) (neg2 b18) (neg2 b14) (neg2 b29)
  have b49 : v 49 := u4x3 h.g6.c1188 b45 b63 (neg2 b76)
  have b32 : v 32 := u9x0 (d2101 v h) (neg2 b49) b63 (neg2 b92) (neg2 b76) b43 b35 (neg2 b31) (neg2 b29)
  have b62 : v 62 := u9x0 (d2102 v h) (neg2 b32) (neg2 b49) b63 (neg2 b92) (neg2 b76) b43 (neg2 b31) (neg2 b29)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  exact u4x4 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31) (neg2 b32)

theorem d2104 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 20 ∨ v 33 ∨ ¬ v 46 ∨ ¬ v 18 ∨ ¬ v 76 ∨ v 43 ∨ v 35 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : ¬ v 88 := u3x0 (d2075 v h) (neg2 b31) (neg2 b29)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b30 : v 30 := u4x0 h.g5.c960 b33 b59 b35
  have b5 : ¬ v 5 := u3x1 (d1778 v h) (neg2 b31) (neg2 b30)
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b47 : v 47 := u4x1 h.g6.c1150 b43 (neg2 b76) b62
  have b19 : ¬ v 19 := u4x1 h.g1.c352 (neg2 b18) (neg2 b46) (neg2 b47)
  have b16 : v 16 := u4x0 h.g4.c797 b19 b59 (neg2 b65)
  have b15 : v 15 := u4x0 h.g4.c776 b19 b20 (neg2 b65)
  exact u4x4 h.g1.c295 (neg2 b15) (neg2 b16) (neg2 b29) (neg2 b30)

theorem d2105 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 46 ∨ ¬ v 18 ∨ ¬ v 14 ∨ v 75 ∨ v 45 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b49 : ¬ v 49 := u4x3 h.g1.c249 (neg2 b8) (neg2 b14) (neg2 b46)
  have b63 : ¬ v 63 := u2x0 (d1873 v h) b15
  exact u5x5 (d2007 v h) b45 b75 b49 (neg2 b89) b63

theorem d2106 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 15 ∨ v 59 ∨ ¬ v 91 ∨ ¬ v 18 ∨ ¬ v 65 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b16 : v 16 := u4x0 h.g4.c797 b19 b59 (neg2 b65)
  have b60 : v 60 := u4x2 h.g4.c770 b15 b19 (neg2 b65)
  have b7 : ¬ v 7 := u3x0 (d1767 v h) (neg2 b16) (neg2 b18)
  exact u3x3 h.g8.c1430 (neg2 b91) (neg2 b60) b7

theorem d2107 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 59 ∨ ¬ v 91 ∨ ¬ v 18 ∨ v 43 ∨ v 45 ∨ v 61 ∨ ¬ v 89 ∨ ¬ v 31 ∨ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b63 : ¬ v 63 := u2x0 (d1873 v h) b15
  have b49 : v 49 := u4x3 h.g6.c1188 b45 b63 (neg2 b76)
  have b52 : v 52 := u7x0 (d2089 v h) b63 (neg2 b49) (neg2 b46) (neg2 b91) (neg2 b89) b78
  have b19 : v 19 := u6x0 (d2106 v h) b15 b59 (neg2 b91) (neg2 b18) (neg2 b65)
  have b47 : ¬ v 47 := u4x3 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b46)
  have b62 : v 62 := u4x3 (d1645 v h) b43 b47 b77
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  have b51 : ¬ v 51 := u3x2 (d1796 v h) (neg2 b5) (neg2 b52)
  have b33 : v 33 := u4x1 h.g5.c958 b30 b59 b61
  have b54 : v 54 := u4x1 h.g6.c1282 b51 b59 b61
  exact u4x4 h.g2.c517 (neg2 b31) (neg2 b33) (neg2 b52) (neg2 b54)

theorem d2108 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 35 ∨ v 45 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : ¬ v 88 := u3x0 (d2075 v h) (neg2 b31) (neg2 b29)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b43 : ¬ v 43 := u5x0 (d2083 v h) b35 b45 (neg2 b31) (neg2 b29)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b18 : v 18 := u6x0 (d2091 v h) (neg2 b14) b35 b45 (neg2 b31) (neg2 b29)
  have b92 : ¬ v 92 := u6x0 (d2103 v h) (neg2 b14) b35 b45 (neg2 b31) (neg2 b29)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b8 : ¬ v 8 := u7x0 (d2105 v h) (neg2 b46) (neg2 b18) (neg2 b14) b75 b45 (neg2 b89)
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b15 : v 15 := u10x0 (d2107 v h) b59 (neg2 b91) (neg2 b18) b43 b45 b61 (neg2 b89) (neg2 b31) b78
  have b32 : ¬ v 32 := u4x3 h.g1.c297 (neg2 b15) (neg2 b18) (neg2 b29)
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  have b12 : ¬ v 12 := u3x1 (d1817 v h) (neg2 b34) (neg2 b29)
  have b20 : ¬ v 20 := u4x1 h.g1.c299 (neg2 b15) (neg2 b29) (neg2 b34)
  have b68 : v 68 := u3x0 (d1870 v h) b12 b8
  have b33 : v 33 := u10x2 (d2104 v h) b59 b20 (neg2 b46) (neg2 b18) (neg2 b76) b43 b35 (neg2 b31) (neg2 b29)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b22 : ¬ v 22 := u4x0 h.g1.c380 (neg2 b24) (neg2 b29) (neg2 b31)
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  exact u4x4 h.g4.c854 b22 b26 (neg2 b67) (neg2 b68)

theorem d2109 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 45 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : ¬ v 88 := u3x0 (d2075 v h) (neg2 b31) (neg2 b29)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b43 : ¬ v 43 := u5x0 (d2083 v h) b35 b45 (neg2 b31) (neg2 b29)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b14 : ¬ v 14 := u5x0 (d2108 v h) b35 b45 (neg2 b31) (neg2 b29)
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b64 : v 64 := u3x1 (d1857 v h) b14 b6
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b18 : v 18 := u4x0 h.g4.c809 b66 (neg2 b64) (neg2 b65)
  have b32 : v 32 := u4x0 h.g5.c1002 b66 b34 b35
  have b15 : ¬ v 15 := u4x0 h.g1.c297 (neg2 b18) (neg2 b29) (neg2 b32)
  have b63 : ¬ v 63 := u2x0 (d1873 v h) b15
  have b91 : ¬ v 91 := u10x2 (d2107 v h) b15 b59 (neg2 b18) b43 b45 b61 (neg2 b89) (neg2 b31) b78
  have b19 : v 19 := u4x1 h.g4.c773 b15 (neg2 b64) (neg2 b65)
  have b49 : v 49 := u4x3 h.g6.c1188 b45 b63 (neg2 b76)
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b33 : ¬ v 33 := u4x3 h.g1.c310 (neg2 b18) (neg2 b19) (neg2 b32)
  have b62 : v 62 := u9x0 (d2102 v h) (neg2 b32) (neg2 b49) b63 (neg2 b92) (neg2 b76) b43 (neg2 b31) (neg2 b29)
  have b30 : v 30 := u4x0 h.g5.c960 b33 b59 b35
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  exact u3x3 (d1778 v h) (neg2 b31) (neg2 b5) (neg2 b30)

theorem d2110 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 49 ∨ ¬ v 76 ∨ ¬ v 24 ∨ v 63 ∨ v 59 ∨ ¬ v 35 ∨ v 61 ∨ ¬ v 89 ∨ ¬ v 31 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b13 : ¬ v 13 := u3x0 (d1782 v h) (neg2 b30) (neg2 b35)
  have b5 : ¬ v 5 := u3x1 (d1778 v h) (neg2 b31) (neg2 b30)
  have b44 : ¬ v 44 := u4x2 h.g2.c494 (neg2 b30) (neg2 b35) (neg2 b49)
  have b23 : ¬ v 23 := u4x0 h.g1.c385 (neg2 b24) (neg2 b30) (neg2 b31)
  have b60 : ¬ v 60 := u3x2 (d1842 v h) b5 b13
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b47 : v 47 := u4x1 h.g6.c1177 b44 (neg2 b76) b61
  have b26 : v 26 := u4x1 h.g4.c877 b23 b59 b61
  exact u8x8 (d1577 v h) b63 (neg2 b26) (neg2 b24) (neg2 b47) b50 b62 b60 (neg2 b76)

theorem d2111 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 24 ∨ v 63 ∨ v 45 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b35 : v 35 := u4x0 (d2109 v h) b45 (neg2 b31) (neg2 b29)
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : ¬ v 88 := u3x0 (d2075 v h) (neg2 b31) (neg2 b29)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b49 : v 49 := u4x3 h.g6.c1188 b45 b63 (neg2 b76)
  have b43 : ¬ v 43 := u4x2 h.g2.c489 (neg2 b29) (neg2 b35) (neg2 b49)
  have b30 : ¬ v 30 := u11x0 (d2110 v h) (neg2 b49) (neg2 b76) (neg2 b24) b63 b59 (neg2 b35) b61 (neg2 b89) (neg2 b31) b50
  have b33 : v 33 := u4x1 h.g5.c958 b30 b59 b61
  have b47 : ¬ v 47 := u4x2 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b49)
  have b5 : ¬ v 5 := u6x1 (d2088 v h) (neg2 b24) b59 (neg2 b33) b61 (neg2 b31)
  have b62 : v 62 := u4x3 (d1645 v h) b43 b47 b77
  exact u3x3 h.g7.c1413 (neg2 b89) (neg2 b62) b5

theorem d2112 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 63 ∨ ¬ v 12 ∨ ¬ v 35 ∨ v 45 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : ¬ v 49 := u4x3 h.g2.c489 (neg2 b29) (neg2 b35) (neg2 b43)
  have b48 : ¬ v 48 := u3x0 (d1829 v h) (neg2 b43) (neg2 b12)
  exact u4x4 h.g6.c1191 b45 b63 b48 b49

theorem d2113 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 45 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : ¬ v 88 := u3x0 (d2075 v h) (neg2 b31) (neg2 b29)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b35 : v 35 := u4x0 (d2109 v h) b45 (neg2 b31) (neg2 b29)
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b64 : v 64 := u3x1 (d1857 v h) b14 b6
  have b18 : v 18 := u4x0 h.g4.c809 b66 (neg2 b64) (neg2 b65)
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b63 : ¬ v 63 := u2x0 (d1873 v h) b15
  have b43 : ¬ v 43 := u6x0 (d2112 v h) b63 (neg2 b12) (neg2 b35) b45 (neg2 b29)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b91 : ¬ v 91 := u10x2 (d2107 v h) b15 b59 (neg2 b18) b43 b45 b61 (neg2 b89) (neg2 b31) b78
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b24 : ¬ v 24 := u6x1 (d2111 v h) (neg2 b76) b63 b45 (neg2 b31) (neg2 b29)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  exact u3x3 h.g7.c1415 (neg2 b89) (neg2 b68) b24

theorem d2114 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : ¬ v 88 := u3x0 (d2075 v h) (neg2 b31) (neg2 b29)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b35 : v 35 := u4x0 (d2109 v h) b45 (neg2 b31) (neg2 b29)
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b64 : v 64 := u3x1 (d1857 v h) b14 b6
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b18 : v 18 := u4x0 h.g4.c809 b66 (neg2 b64) (neg2 b65)
  have b15 : v 15 := u4x0 (d2113 v h) b45 (neg2 b31) (neg2 b29)
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b32 : ¬ v 32 := u4x3 h.g1.c297 (neg2 b15) (neg2 b18) (neg2 b29)
  have b67 : v 67 := u3x0 (d1866 v h) b14 b8
  have b68 : v 68 := u4x3 h.g5.c1000 b32 b66 b34
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b22 : ¬ v 22 := u4x0 h.g1.c380 (neg2 b24) (neg2 b29) (neg2 b31)
  have b26 : v 26 := u4x1 h.g4.c854 b22 (neg2 b67) (neg2 b68)
  have b33 : ¬ v 33 := u4x3 h.g1.c391 (neg2 b24) (neg2 b26) (neg2 b31)
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b75 : ¬ v 75 := u3x0 (d1712 v h) (neg2 b30) (neg2 b29)
  have b63 : ¬ v 63 := u3x0 (d2061 v h) (neg2 b30) (neg2 b29)
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  exact u6x6 (d2111 v h) (neg2 b76) (neg2 b24) b63 b45 (neg2 b31) (neg2 b29)

theorem d2115 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 35 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : ¬ v 88 := u3x0 (d2075 v h) (neg2 b31) (neg2 b29)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b64 : v 64 := u3x1 (d1857 v h) b14 b6
  have b18 : v 18 := u4x0 h.g4.c809 b66 (neg2 b64) (neg2 b65)
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  have b45 : v 45 := u3x0 (d2114 v h) (neg2 b31) (neg2 b29)
  have b49 : ¬ v 49 := u4x3 h.g2.c498 (neg2 b31) (neg2 b35) (neg2 b45)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b32 : ¬ v 32 := u4x3 h.g1.c297 (neg2 b15) (neg2 b18) (neg2 b29)
  have b67 : v 67 := u3x0 (d1866 v h) b14 b8
  have b68 : v 68 := u4x3 h.g5.c1000 b32 b66 b34
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b22 : ¬ v 22 := u4x0 h.g1.c380 (neg2 b24) (neg2 b29) (neg2 b31)
  have b5 : ¬ v 5 := u6x2 (d1596 v h) b59 b49 (neg2 b45) (neg2 b24) (neg2 b68)
  have b26 : v 26 := u4x1 h.g4.c854 b22 (neg2 b67) (neg2 b68)
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b47 : ¬ v 47 := u4x3 h.g2.c433 (neg2 b24) (neg2 b26) (neg2 b45)
  have b33 : ¬ v 33 := u4x3 h.g1.c391 (neg2 b24) (neg2 b26) (neg2 b31)
  have b44 : v 44 := u6x3 (d1703 v h) b47 b62 b59 (neg2 b35) (neg2 b29)
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  exact u4x4 h.g2.c490 (neg2 b30) (neg2 b31) (neg2 b44) (neg2 b45)

theorem d2116 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 24 ∨ v 59 ∨ v 49 ∨ ¬ v 45 ∨ v 61 ∨ ¬ v 31 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b44 : ¬ v 44 := u4x2 h.g2.c490 (neg2 b30) (neg2 b31) (neg2 b45)
  have b23 : ¬ v 23 := u4x0 h.g1.c385 (neg2 b24) (neg2 b30) (neg2 b31)
  have b47 : v 47 := u4x1 h.g6.c1176 b44 b59 b49
  have b26 : v 26 := u4x1 h.g4.c877 b23 b59 b61
  exact u4x4 h.g2.c433 (neg2 b24) (neg2 b26) (neg2 b45) (neg2 b47)

theorem d2117 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 35 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : ¬ v 88 := u3x0 (d2075 v h) (neg2 b31) (neg2 b29)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b64 : v 64 := u3x1 (d1857 v h) b14 b6
  have b15 : ¬ v 15 := u4x0 (d2115 v h) (neg2 b35) (neg2 b31) (neg2 b29)
  have b19 : v 19 := u4x1 h.g4.c773 b15 (neg2 b64) (neg2 b65)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b18 : v 18 := u4x0 h.g4.c809 b66 (neg2 b64) (neg2 b65)
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  have b45 : v 45 := u3x0 (d2114 v h) (neg2 b31) (neg2 b29)
  have b49 : ¬ v 49 := u4x3 h.g2.c498 (neg2 b31) (neg2 b35) (neg2 b45)
  have b43 : ¬ v 43 := u4x2 h.g2.c485 (neg2 b29) (neg2 b31) (neg2 b45)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b22 : ¬ v 22 := u4x0 h.g1.c380 (neg2 b24) (neg2 b29) (neg2 b31)
  have b30 : ¬ v 30 := u7x0 (d2116 v h) (neg2 b24) b59 b49 (neg2 b45) b61 (neg2 b31)
  have b33 : v 33 := u4x1 h.g5.c958 b30 b59 b61
  have b47 : ¬ v 47 := u4x3 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b45)
  have b32 : ¬ v 32 := u4x2 h.g1.c310 (neg2 b18) (neg2 b19) (neg2 b33)
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b48 : v 48 := u4x2 h.g6.c1155 b43 b47 b49
  have b27 : ¬ v 27 := u4x1 h.g2.c434 (neg2 b24) (neg2 b45) (neg2 b48)
  have b68 : v 68 := u4x3 h.g5.c1000 b32 b66 b34
  exact u4x4 h.g4.c857 b22 b26 b27 (neg2 b68)

theorem d2118 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b45 : v 45 := u3x0 (d2114 v h) (neg2 b31) (neg2 b29)
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : ¬ v 88 := u3x0 (d2075 v h) (neg2 b31) (neg2 b29)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b49 : ¬ v 49 := u4x3 h.g2.c498 (neg2 b31) (neg2 b35) (neg2 b45)
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b64 : v 64 := u3x1 (d1857 v h) b14 b6
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b18 : v 18 := u4x0 h.g4.c809 b66 (neg2 b64) (neg2 b65)
  have b15 : ¬ v 15 := u4x0 (d2115 v h) (neg2 b35) (neg2 b31) (neg2 b29)
  have b63 : ¬ v 63 := u2x0 (d1873 v h) b15
  have b19 : v 19 := u4x1 h.g4.c773 b15 (neg2 b64) (neg2 b65)
  have b24 : ¬ v 24 := u4x0 (d2117 v h) (neg2 b35) (neg2 b31) (neg2 b29)
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b92 : ¬ v 92 := u2x0 h.g8.c1437 b68
  have b32 : v 32 := u4x0 h.g5.c1000 b66 b34 b68
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b33 : ¬ v 33 := u4x3 h.g1.c310 (neg2 b18) (neg2 b19) (neg2 b32)
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b28 : v 28 := u4x3 h.g4.c891 b24 b63 (neg2 b67)
  have b13 : ¬ v 13 := u3x0 (d1782 v h) (neg2 b30) (neg2 b35)
  have b5 : ¬ v 5 := u3x1 (d1778 v h) (neg2 b31) (neg2 b30)
  have b44 : ¬ v 44 := u4x2 h.g2.c490 (neg2 b30) (neg2 b31) (neg2 b45)
  have b23 : ¬ v 23 := u4x0 h.g1.c389 (neg2 b28) (neg2 b30) (neg2 b35)
  have b60 : ¬ v 60 := u3x2 (d1842 v h) b5 b13
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b47 : v 47 := u4x1 h.g6.c1176 b44 b59 b49
  have b26 : v 26 := u4x1 h.g4.c877 b23 b59 b61
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  have b52 : ¬ v 52 := u4x2 h.g3.c580 (neg2 b45) (neg2 b47) (neg2 b54)
  have b56 : ¬ v 56 := u4x3 h.g2.c461 (neg2 b26) (neg2 b28) (neg2 b54)
  exact u5x5 (d2004 v h) b52 b56 (neg2 b89) b63 b78

theorem d2119 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 26 ∨ ¬ v 47 ∨ ¬ v 28 ∨ v 63 ∨ ¬ v 45 ∨ ¬ v 89 ∨ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b52 : ¬ v 52 := u4x2 h.g3.c580 (neg2 b45) (neg2 b47) (neg2 b54)
  have b56 : ¬ v 56 := u4x3 h.g2.c461 (neg2 b26) (neg2 b28) (neg2 b54)
  exact u5x5 (d2004 v h) b52 b56 (neg2 b89) b63 b78

theorem d2120 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 30 ∨ v 59 ∨ ¬ v 89 ∨ ¬ v 31 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : ¬ v 5 := u3x1 (d1778 v h) (neg2 b31) (neg2 b30)
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b80 : v 80 := u4x2 (d1595 v h) b50 b62 b54
  have b51 : v 51 := u5x1 (d1702 v h) b54 b50 b62 b59
  have b52 : v 52 := u3x2 h.g7.c1419 (neg2 b89) (neg2 b80)
  exact u4x4 h.g2.c511 (neg2 b30) (neg2 b31) (neg2 b51) (neg2 b52)

theorem d2121 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ v 24 ∨ v 59 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : ¬ v 88 := u3x0 (d2075 v h) (neg2 b31) (neg2 b29)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b92 : ¬ v 92 := u2x0 h.g8.c1437 b68
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b45 : v 45 := u3x0 (d2114 v h) (neg2 b31) (neg2 b29)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b5 : ¬ v 5 := u3x1 (d1778 v h) (neg2 b31) (neg2 b30)
  have b63 : ¬ v 63 := u3x0 (d2061 v h) (neg2 b30) (neg2 b29)
  have b44 : ¬ v 44 := u4x2 h.g2.c490 (neg2 b30) (neg2 b31) (neg2 b45)
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b28 : v 28 := u4x3 h.g4.c891 b24 b63 (neg2 b67)
  have b47 : v 47 := u4x1 h.g6.c1174 b44 b59 b61
  have b54 : v 54 := u6x0 (d2120 v h) (neg2 b30) b59 (neg2 b89) (neg2 b31) b50
  have b26 : ¬ v 26 := u8x1 (d2119 v h) (neg2 b54) (neg2 b47) (neg2 b28) b63 (neg2 b45) (neg2 b89) b78
  have b22 : v 22 := u4x0 h.g4.c853 b26 (neg2 b67) b62
  have b23 : v 23 := u4x0 h.g4.c877 b26 b59 b61
  exact u4x4 h.g1.c379 (neg2 b22) (neg2 b23) (neg2 b29) (neg2 b30)

theorem d2122 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 59 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b35 : ¬ v 35 := u3x0 (d2118 v h) (neg2 b31) (neg2 b29)
  have b45 : v 45 := u3x0 (d2114 v h) (neg2 b31) (neg2 b29)
  have b43 : ¬ v 43 := u4x2 h.g2.c485 (neg2 b29) (neg2 b31) (neg2 b45)
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : ¬ v 88 := u3x0 (d2075 v h) (neg2 b31) (neg2 b29)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b92 : ¬ v 92 := u2x0 h.g8.c1437 b68
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b30 : ¬ v 30 := u5x0 (d2121 v h) b24 b59 (neg2 b31) (neg2 b29)
  have b33 : v 33 := u4x1 h.g5.c958 b30 b59 b61
  have b47 : ¬ v 47 := u4x3 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b45)
  have b44 : v 44 := u4x0 h.g6.c1174 b47 b59 b61
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b52 : ¬ v 52 := u7x0 (d2028 v h) (neg2 b44) (neg2 b33) b61 (neg2 b45) b59 (neg2 b31)
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b80 : ¬ v 80 := u3x1 h.g7.c1419 (neg2 b89) b52
  have b48 : v 48 := u4x2 h.g6.c1153 b43 b47 b62
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b54 : v 54 := u4x3 (d1595 v h) b50 b62 b80
  have b34 : ¬ v 34 := u4x1 h.g2.c497 (neg2 b31) (neg2 b45) (neg2 b48)
  have b53 : v 53 := u3x2 h.g8.c1436 (neg2 b91) (neg2 b79)
  have b32 : v 32 := u4x0 h.g5.c1002 b66 b34 b35
  exact u4x4 h.g3.c520 (neg2 b32) (neg2 b33) (neg2 b53) (neg2 b54)

theorem d2123 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 24 ∨ v 59 ∨ ¬ v 45 ∨ v 61 ∨ ¬ v 31 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : ¬ v 47 := u4x3 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b45)
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b44 : v 44 := u4x0 h.g6.c1174 b47 b59 b61
  have b23 : v 23 := u4x0 h.g4.c877 b26 b59 b61
  exact u4x4 h.g2.c427 (neg2 b23) (neg2 b24) (neg2 b44) (neg2 b45)

theorem d2124 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b35 : ¬ v 35 := u3x0 (d2118 v h) (neg2 b31) (neg2 b29)
  have b45 : v 45 := u3x0 (d2114 v h) (neg2 b31) (neg2 b29)
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : ¬ v 88 := u3x0 (d2075 v h) (neg2 b31) (neg2 b29)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b24 : v 24 := u4x0 (d2122 v h) b59 (neg2 b31) (neg2 b29)
  have b33 : ¬ v 33 := u6x0 (d2123 v h) (neg2 b24) b59 (neg2 b45) b61 (neg2 b31)
  have b30 : v 30 := u4x0 h.g5.c960 b33 b59 b35
  have b5 : ¬ v 5 := u3x1 (d1778 v h) (neg2 b31) (neg2 b30)
  have b63 : ¬ v 63 := u3x0 (d2061 v h) (neg2 b30) (neg2 b29)
  have b44 : ¬ v 44 := u4x2 h.g2.c490 (neg2 b30) (neg2 b31) (neg2 b45)
  have b49 : v 49 := u7x3 (d2116 v h) (neg2 b30) (neg2 b24) b59 (neg2 b45) b61 (neg2 b31)
  have b54 : v 54 := u6x0 (d2120 v h) (neg2 b30) b59 (neg2 b89) (neg2 b31) b50
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b47 : v 47 := u4x1 h.g6.c1174 b44 b59 b61
  have b52 : v 52 := u7x0 (d2096 v h) (neg2 b49) b63 (neg2 b47) b62 (neg2 b89) b50
  exact u4x4 h.g3.c580 (neg2 b45) (neg2 b47) (neg2 b52) (neg2 b54)

theorem d2125 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 47 ∨ ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : ¬ v 88 := u3x0 (d2075 v h) (neg2 b31) (neg2 b29)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b5 : ¬ v 5 := u3x1 (d1778 v h) (neg2 b31) (neg2 b30)
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b63 : ¬ v 63 := u3x0 (d2061 v h) (neg2 b30) (neg2 b29)
  have b35 : ¬ v 35 := u3x0 (d2118 v h) (neg2 b31) (neg2 b29)
  have b45 : v 45 := u3x0 (d2114 v h) (neg2 b31) (neg2 b29)
  have b43 : ¬ v 43 := u4x2 h.g2.c485 (neg2 b29) (neg2 b31) (neg2 b45)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b23 : ¬ v 23 := u4x0 h.g1.c385 (neg2 b24) (neg2 b30) (neg2 b31)
  have b26 : ¬ v 26 := u4x1 h.g2.c433 (neg2 b24) (neg2 b45) (neg2 b47)
  have b67 : ¬ v 67 := u4x2 h.g4.c880 b23 b26 b61
  have b27 : v 27 := u4x2 h.g4.c883 b23 b26 b61
  have b91 : ¬ v 91 := u2x0 h.g8.c1429 b67
  have b32 : v 32 := u4x0 h.g5.c996 b66 b67 b35
  have b48 : ¬ v 48 := u4x3 h.g2.c434 (neg2 b24) (neg2 b27) (neg2 b45)
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b46 : ¬ v 46 := u4x3 h.g2.c495 (neg2 b31) (neg2 b32) (neg2 b45)
  have b77 : ¬ v 77 := u4x3 h.g6.c1217 b46 b66 b48
  have b49 : v 49 := u4x3 h.g6.c1212 b46 b66 b67
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  exact u9x9 (d2102 v h) b62 (neg2 b32) (neg2 b49) b63 (neg2 b92) (neg2 b76) b43 (neg2 b31) (neg2 b29)

theorem d2126 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : ¬ v 5 := u3x1 (d1778 v h) (neg2 b31) (neg2 b30)
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b59 : v 59 := u3x0 (d2124 v h) (neg2 b31) (neg2 b29)
  have b14 : v 14 := u3x0 (d1860 v h) (neg2 b59) b6
  have b35 : ¬ v 35 := u3x0 (d2118 v h) (neg2 b31) (neg2 b29)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b8 : v 8 := u3x2 (d1867 v h) (neg2 b59) b68
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  have b11 : ¬ v 11 := u3x0 (d1781 v h) (neg2 b30) (neg2 b34)
  have b13 : v 13 := u3x2 (d1845 v h) b5 b11
  have b7 : v 7 := u4x0 h.g3.c649 b66 b11 b68
  exact u4x4 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8) (neg2 b14)

theorem d2127 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b59 : v 59 := u3x0 (d2124 v h) (neg2 b31) (neg2 b29)
  have b35 : ¬ v 35 := u3x0 (d2118 v h) (neg2 b31) (neg2 b29)
  have b45 : v 45 := u3x0 (d2114 v h) (neg2 b31) (neg2 b29)
  have b43 : ¬ v 43 := u4x2 h.g2.c485 (neg2 b29) (neg2 b31) (neg2 b45)
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : ¬ v 88 := u3x0 (d2075 v h) (neg2 b31) (neg2 b29)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b5 : ¬ v 5 := u3x1 (d1778 v h) (neg2 b31) (neg2 b30)
  have b44 : ¬ v 44 := u4x2 h.g2.c490 (neg2 b30) (neg2 b31) (neg2 b45)
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b68 : v 68 := u4x0 (d2126 v h) (neg2 b30) (neg2 b31) (neg2 b29)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b47 : ¬ v 47 := u5x1 (d2125 v h) (neg2 b24) (neg2 b30) (neg2 b31) (neg2 b29)
  have b48 : v 48 := u4x2 h.g6.c1180 b44 b47 b61
  have b77 : v 77 := u4x2 (d1645 v h) b43 b47 b62
  have b34 : ¬ v 34 := u4x1 h.g2.c497 (neg2 b31) (neg2 b45) (neg2 b48)
  have b32 : v 32 := u4x0 h.g5.c1002 b66 b34 b35
  have b8 : ¬ v 8 := u3x0 (d1815 v h) (neg2 b32) (neg2 b29)
  have b46 : ¬ v 46 := u4x3 h.g2.c495 (neg2 b31) (neg2 b32) (neg2 b45)
  have b91 : ¬ v 91 := u3x0 h.g8.c1431 (neg2 b59) b8
  have b92 : ¬ v 92 := u3x0 h.g8.c1443 (neg2 b77) b46
  exact u3x3 h.g7.c1420 b90 b91 b92

theorem d2128 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b59 : v 59 := u3x0 (d2124 v h) (neg2 b31) (neg2 b29)
  have b14 : v 14 := u3x0 (d1860 v h) (neg2 b59) b6
  have b45 : v 45 := u3x0 (d2114 v h) (neg2 b31) (neg2 b29)
  have b43 : ¬ v 43 := u4x2 h.g2.c485 (neg2 b29) (neg2 b31) (neg2 b45)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : ¬ v 88 := u3x0 (d2075 v h) (neg2 b31) (neg2 b29)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b8 : ¬ v 8 := u3x0 (d1815 v h) (neg2 b32) (neg2 b29)
  have b46 : ¬ v 46 := u4x3 h.g2.c495 (neg2 b31) (neg2 b32) (neg2 b45)
  have b91 : ¬ v 91 := u3x0 h.g8.c1431 (neg2 b59) b8
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b63 : ¬ v 63 := u5x0 (d2100 v h) (neg2 b92) (neg2 b18) (neg2 b14) (neg2 b29)
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b49 : v 49 := u4x3 h.g6.c1215 b46 b66 (neg2 b76)
  have b62 : v 62 := u9x0 (d2102 v h) (neg2 b32) (neg2 b49) b63 (neg2 b92) (neg2 b76) b43 (neg2 b31) (neg2 b29)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  exact u4x4 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31) (neg2 b32)

theorem d2129 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 24 ∨ v 48 ∨ ¬ v 67 ∨ ¬ v 45 ∨ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b44 : ¬ v 44 := u3x0 (d1790 v h) (neg2 b5) (neg2 b45)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b47 : v 47 := u4x1 h.g6.c1180 b44 b48 b61
  have b26 : v 26 := u4x1 h.g4.c880 b23 (neg2 b67) b61
  exact u4x4 h.g2.c433 (neg2 b24) (neg2 b26) (neg2 b45) (neg2 b47)

theorem d2130 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b45 : v 45 := u3x0 (d2114 v h) (neg2 b31) (neg2 b29)
  have b35 : ¬ v 35 := u3x0 (d2118 v h) (neg2 b31) (neg2 b29)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b32 : ¬ v 32 := u3x0 (d2128 v h) (neg2 b31) (neg2 b29)
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  have b48 : ¬ v 48 := u4x3 h.g2.c497 (neg2 b31) (neg2 b34) (neg2 b45)
  have b67 : v 67 := u4x2 h.g5.c996 b32 b66 b35
  have b43 : ¬ v 43 := u4x2 h.g2.c485 (neg2 b29) (neg2 b31) (neg2 b45)
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : ¬ v 88 := u3x0 (d2075 v h) (neg2 b31) (neg2 b29)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b22 : ¬ v 22 := u4x0 h.g1.c380 (neg2 b24) (neg2 b29) (neg2 b31)
  have b5 : ¬ v 5 := u6x0 (d2129 v h) (neg2 b24) b48 (neg2 b67) (neg2 b45) b61
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b26 : v 26 := u4x1 h.g4.c853 b22 (neg2 b67) b62
  have b47 : v 47 := u4x1 h.g6.c1153 b43 b48 b62
  exact u4x4 h.g2.c433 (neg2 b24) (neg2 b26) (neg2 b45) (neg2 b47)

theorem d2132 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 62 ∨ ¬ v 47 ∨ ¬ v 46 ∨ ¬ v 8 ∨ ¬ v 91 ∨ ¬ v 45 ∨ ¬ v 89 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  have b53 : ¬ v 53 := u5x4 (d1496 v h) (neg2 b46) (neg2 b8) b60 b62
  have b52 : ¬ v 52 := u4x2 h.g3.c580 (neg2 b45) (neg2 b47) (neg2 b54)
  have b79 : ¬ v 79 := u3x1 h.g8.c1436 (neg2 b91) b53
  have b80 : ¬ v 80 := u3x1 h.g7.c1419 (neg2 b89) b52
  exact u3x3 h.g8.c1448 b78 b79 b80

theorem d2133 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 47 ∨ ¬ v 46 ∨ v 68 ∨ ¬ v 8 ∨ ¬ v 91 ∨ ¬ v 14 ∨ ¬ v 45 ∨ ¬ v 89 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b60 : v 60 := u9x0 (d2132 v h) b62 (neg2 b47) (neg2 b46) (neg2 b8) (neg2 b91) (neg2 b45) (neg2 b89) b50
  have b13 : v 13 := u3x1 (d1842 v h) b5 (neg2 b60)
  have b7 : v 7 := u3x2 (d1849 v h) (neg2 b60) b68
  exact u4x4 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8) (neg2 b14)

theorem d2134 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b6 : ¬ v 6 := u3x1 (d1814 v h) (neg2 b31) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : ¬ v 88 := u3x0 (d2075 v h) (neg2 b31) (neg2 b29)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b45 : v 45 := u3x0 (d2114 v h) (neg2 b31) (neg2 b29)
  have b43 : ¬ v 43 := u4x2 h.g2.c485 (neg2 b29) (neg2 b31) (neg2 b45)
  have b35 : ¬ v 35 := u3x0 (d2118 v h) (neg2 b31) (neg2 b29)
  have b59 : v 59 := u3x0 (d2124 v h) (neg2 b31) (neg2 b29)
  have b14 : v 14 := u3x0 (d1860 v h) (neg2 b59) b6
  have b30 : ¬ v 30 := u3x0 (d2127 v h) (neg2 b31) (neg2 b29)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b32 : ¬ v 32 := u3x0 (d2128 v h) (neg2 b31) (neg2 b29)
  have b70 : ¬ v 70 := u4x2 h.g5.c999 b32 b66 b35
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b48 : ¬ v 48 := u4x3 h.g2.c497 (neg2 b31) (neg2 b34) (neg2 b45)
  have b92 : ¬ v 92 := u3x0 h.g8.c1441 (neg2 b71) b32
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b8 : v 8 := u3x2 h.g8.c1431 (neg2 b91) (neg2 b59)
  have b24 : ¬ v 24 := u3x0 (d2130 v h) (neg2 b31) (neg2 b29)
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b46 : v 46 := u4x0 h.g6.c1216 b66 b48 b68
  have b49 : ¬ v 49 := u4x3 h.g1.c249 (neg2 b8) (neg2 b14) (neg2 b46)
  have b47 : v 47 := u4x1 h.g6.c1155 b43 b48 b49
  have b5 : v 5 := u10x0 (d2133 v h) (neg2 b47) (neg2 b46) b68 (neg2 b8) (neg2 b91) (neg2 b14) (neg2 b45) (neg2 b89) b50
  have b11 : ¬ v 11 := u4x1 h.g0.c77 (neg2 b5) (neg2 b31) (neg2 b34)
  have b7 : ¬ v 7 := u4x1 h.g0.c117 (neg2 b5) (neg2 b45) (neg2 b46)
  exact u4x4 h.g3.c649 b7 b66 b11 b68

theorem d2135 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 8 ∨ v 75 ∨ v 48 ∨ ¬ v 47 ∨ ¬ v 89 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b63 : ¬ v 63 := u3x0 (d2061 v h) (neg2 b30) (neg2 b29)
  have b64 : v 64 := u6x0 (d1709 v h) (neg2 b91) b32 b63 (neg2 b69) (neg2 b29)
  have b18 : v 18 := u4x0 h.g4.c809 b66 (neg2 b64) (neg2 b65)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b19 : v 19 := u4x1 h.g4.c773 b15 (neg2 b64) (neg2 b65)
  have b46 : ¬ v 46 := u4x2 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b47)
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b77 : ¬ v 77 := u4x3 h.g6.c1217 b46 b66 b48
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d2137 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 36 ∨ ¬ v 53 ∨ ¬ v 55 ∨ v 62 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b72 : ¬ v 72 := u2x0 (d1876 v h) b36
  have b41 : v 41 := u4x2 h.g5.c1045 b36 b40 b62
  have b73 : ¬ v 73 := u4x2 h.g5.c1042 b36 b40 b62
  have b39 : ¬ v 39 := u4x0 h.g3.c563 (neg2 b41) (neg2 b53) (neg2 b55)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  exact u3x3 h.g8.c1442 (neg2 b92) (neg2 b74) b39

theorem d2138 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 53 ∨ ¬ v 55 ∨ ¬ v 13 ∨ v 61 ∨ v 62 ∨ ¬ v 19 ∨ v 46 ∨ ¬ v 18 ∨ ¬ v 92 ∨ v 48 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b40 : v 40 := u6x0 (d2137 v h) b36 (neg2 b53) (neg2 b55) b62 (neg2 b92)
  have b39 : ¬ v 39 := u4x2 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b40)
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  exact u9x9 (d1647 v h) b36 b48 b46 b74 b39 (neg2 b13) b62 b61 b66

theorem d2139 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 52 ∨ v 7 ∨ ¬ v 19 ∨ ¬ v 30 ∨ v 46 ∨ v 23 ∨ ¬ v 92 ∨ ¬ v 8 ∨ ¬ v 59 ∨ v 48 ∨ ¬ v 89 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b62 : ¬ v 62 := u3x1 h.g8.c1438 (neg2 b92) b7
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b63 : ¬ v 63 := u2x0 (d1873 v h) b15
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b14 : v 14 := u3x0 (d1860 v h) (neg2 b59) b6
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b67 : v 67 := u4x2 h.g5.c996 b32 b66 b35
  have b11 : ¬ v 11 := u3x0 (d1781 v h) (neg2 b30) (neg2 b34)
  have b26 : v 26 := u4x1 h.g4.c880 b23 (neg2 b67) b61
  have b13 : v 13 := u3x2 (d1854 v h) b7 b11
  have b54 : ¬ v 54 := u4x3 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b52)
  have b55 : v 55 := u4x2 h.g6.c1261 b50 b54 b62
  have b80 : v 80 := u4x2 (d1595 v h) b50 b62 b54
  have b53 : v 53 := u3x2 h.g8.c1444 (neg2 b92) (neg2 b80)
  have b36 : v 36 := u12x0 (d2138 v h) (neg2 b53) (neg2 b55) (neg2 b13) b61 b62 (neg2 b19) b46 (neg2 b18) (neg2 b92) b48 b66
  have b39 : ¬ v 39 := u3x1 (d1821 v h) (neg2 b36) (neg2 b8)
  have b42 : ¬ v 42 := u3x1 (d1824 v h) (neg2 b36) (neg2 b14)
  have b41 : ¬ v 41 := u4x3 h.g2.c467 (neg2 b29) (neg2 b34) (neg2 b36)
  exact u4x4 h.g6.c1110 b39 b66 b41 b42

theorem d2140 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 19 ∨ ¬ v 30 ∨ v 46 ∨ v 23 ∨ ¬ v 92 ∨ ¬ v 8 ∨ ¬ v 59 ∨ v 48 ∨ ¬ v 47 ∨ ¬ v 89 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b49 : v 49 := u4x3 h.g6.c1218 b46 b66 b48
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b63 : ¬ v 63 := u2x0 (d1873 v h) b15
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b62 : ¬ v 62 := u3x1 h.g8.c1438 (neg2 b92) b7
  have b52 : v 52 := u7x0 (d2096 v h) (neg2 b49) b63 (neg2 b47) b62 (neg2 b89) b50
  have b6 : v 6 := u13x0 (d2139 v h) (neg2 b52) b7 (neg2 b19) (neg2 b30) b46 b23 (neg2 b92) (neg2 b8) (neg2 b59) b48 (neg2 b89) (neg2 b29)
  have b53 : ¬ v 53 := u4x3 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b52)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b54 : v 54 := u4x3 (d1595 v h) b50 b62 b80
  have b56 : v 56 := u4x3 h.g7.c1323 b53 b66 (neg2 b79)
  exact u4x4 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b54) (neg2 b56)

theorem d2141 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 34 ∨ ¬ v 14 ∨ ¬ v 8 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b39 : ¬ v 39 := u3x1 (d1821 v h) (neg2 b36) (neg2 b8)
  have b42 : ¬ v 42 := u3x1 (d1824 v h) (neg2 b36) (neg2 b14)
  have b41 : ¬ v 41 := u4x3 h.g2.c467 (neg2 b29) (neg2 b34) (neg2 b36)
  exact u4x4 h.g6.c1110 b39 b66 b41 b42

theorem d2142 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 72 ∨ ¬ v 51 ∨ ¬ v 56 ∨ v 61 ∨ ¬ v 49 ∨ ¬ v 92 ∨ ¬ v 47 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b42 : v 42 := u4x3 h.g6.c1107 b39 b66 (neg2 b73)
  have b40 : ¬ v 40 := u4x0 h.g3.c545 (neg2 b42) (neg2 b47) (neg2 b49)
  have b37 : ¬ v 37 := u4x0 h.g3.c557 (neg2 b42) (neg2 b51) (neg2 b56)
  exact u4x4 h.g5.c1069 b37 b40 (neg2 b73) b61

theorem d2143 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 30 ∨ v 46 ∨ ¬ v 92 ∨ ¬ v 8 ∨ ¬ v 59 ∨ v 48 ∨ ¬ v 47 ∨ ¬ v 5 ∨ ¬ v 89 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b49 : v 49 := u4x3 h.g6.c1218 b46 b66 b48
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b63 : ¬ v 63 := u2x0 (d1873 v h) b15
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b7 : v 7 := u12x0 (d2140 v h) (neg2 b19) (neg2 b30) b46 b23 (neg2 b92) (neg2 b8) (neg2 b59) b48 (neg2 b47) (neg2 b89) (neg2 b29)
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b53 : ¬ v 53 := u7x5 (d1483 v h) (neg2 b5) (neg2 b8) (neg2 b59) (neg2 b7) b78 (neg2 b92)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b14 : v 14 := u3x0 (d1860 v h) (neg2 b59) b6
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b56 : v 56 := u4x3 h.g7.c1323 b53 b66 (neg2 b79)
  have b54 : ¬ v 54 := u4x2 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b56)
  have b51 : v 51 := u4x0 h.g7.c1285 b54 (neg2 b79) b61
  have b36 : ¬ v 36 := u5x0 (d2141 v h) (neg2 b34) (neg2 b14) (neg2 b8) (neg2 b29)
  have b72 : ¬ v 72 := u2x0 (d1876 v h) b36
  have b39 : v 39 := u9x0 (d2142 v h) b72 (neg2 b51) (neg2 b56) b61 (neg2 b49) (neg2 b92) (neg2 b47) b66
  have b42 : ¬ v 42 := u4x3 h.g1.c228 (neg2 b8) (neg2 b14) (neg2 b39)
  have b37 : ¬ v 37 := u3x0 (d1785 v h) (neg2 b39) (neg2 b7)
  have b38 : ¬ v 38 := u4x2 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b39)
  have b40 : ¬ v 40 := u4x3 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39)
  have b73 : ¬ v 73 := u4x2 h.g5.c1071 b37 b40 b42
  have b74 : ¬ v 74 := u3x1 h.g7.c1417 (neg2 b89) b38
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d2144 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 12 ∨ ¬ v 60 ∨ ¬ v 30 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b13 : ¬ v 13 := u3x0 (d1782 v h) (neg2 b30) (neg2 b35)
  have b6 : v 6 := u3x2 (d1863 v h) b14 b12
  have b7 : v 7 := u4x0 h.g3.c648 b66 (neg2 b60) b13
  exact u4x4 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d2145 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ v 46 ∨ ¬ v 92 ∨ ¬ v 8 ∨ ¬ v 59 ∨ v 48 ∨ ¬ v 47 ∨ ¬ v 5 ∨ ¬ v 89 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b63 : ¬ v 63 := u2x0 (d1873 v h) b15
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b19 : ¬ v 19 := u11x0 (d2143 v h) (neg2 b30) b46 (neg2 b92) (neg2 b8) (neg2 b59) b48 (neg2 b47) (neg2 b5) (neg2 b89) (neg2 b29)
  have b20 : v 20 := u4x2 h.g4.c776 b15 b19 (neg2 b65)
  have b64 : ¬ v 64 := u4x2 h.g4.c773 b15 b19 (neg2 b65)
  have b60 : v 60 := u4x2 h.g4.c770 b15 b19 (neg2 b65)
  have b12 : ¬ v 12 := u4x1 h.g0.c164 (neg2 b8) (neg2 b18) (neg2 b20)
  have b35 : ¬ v 35 := u7x0 (d2144 v h) b12 (neg2 b60) (neg2 b30) (neg2 b8) (neg2 b5) (neg2 b29)
  exact u4x4 h.g5.c969 b31 b63 b64 b35

theorem d2146 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 92 ∨ ¬ v 8 ∨ ¬ v 59 ∨ v 48 ∨ ¬ v 47 ∨ ¬ v 5 ∨ ¬ v 89 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b63 : ¬ v 63 := u2x0 (d1873 v h) b15
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b49 : v 49 := u4x3 h.g6.c1218 b46 b66 b48
  have b30 : ¬ v 30 := u10x0 (d2145 v h) b46 (neg2 b92) (neg2 b8) (neg2 b59) b48 (neg2 b47) (neg2 b5) (neg2 b89) (neg2 b29)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b6 : v 6 := u3x2 (d1860 v h) b14 (neg2 b59)
  have b7 : ¬ v 7 := u4x1 h.g0.c12 (neg2 b5) (neg2 b6) (neg2 b8)
  have b62 : ¬ v 62 := u3x1 h.g8.c1438 (neg2 b92) b7
  have b52 : v 52 := u7x0 (d2096 v h) (neg2 b49) b63 (neg2 b47) b62 (neg2 b89) b50
  have b53 : ¬ v 53 := u4x3 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b52)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b54 : v 54 := u4x3 (d1595 v h) b50 b62 b80
  have b56 : v 56 := u4x3 h.g7.c1323 b53 b66 (neg2 b79)
  exact u4x4 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b54) (neg2 b56)

theorem d2147 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 59 ∨ v 75 ∨ v 48 ∨ ¬ v 47 ∨ ¬ v 5 ∨ ¬ v 89 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b91 : ¬ v 91 := u7x0 (d2135 v h) (neg2 b8) b75 b48 (neg2 b47) (neg2 b89) (neg2 b29)
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b63 : ¬ v 63 := u2x0 (d1873 v h) b15
  have b46 : v 46 := u9x0 (d2146 v h) (neg2 b92) (neg2 b8) (neg2 b59) b48 (neg2 b47) (neg2 b5) (neg2 b89) (neg2 b29)
  have b19 : ¬ v 19 := u4x1 h.g1.c352 (neg2 b18) (neg2 b46) (neg2 b47)
  have b64 : ¬ v 64 := u4x2 h.g4.c773 b15 b19 (neg2 b65)
  have b60 : v 60 := u4x2 h.g4.c770 b15 b19 (neg2 b65)
  have b35 : v 35 := u4x3 h.g5.c969 b31 b63 b64
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b6 : v 6 := u3x2 (d1860 v h) b14 (neg2 b59)
  have b7 : ¬ v 7 := u4x1 h.g0.c12 (neg2 b5) (neg2 b6) (neg2 b8)
  have b45 : ¬ v 45 := u4x2 h.g1.c243 (neg2 b6) (neg2 b8) (neg2 b46)
  have b62 : ¬ v 62 := u3x1 h.g8.c1438 (neg2 b92) b7
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b49 : v 49 := u4x3 h.g6.c1191 b45 b63 b48
  have b52 : v 52 := u7x0 (d2096 v h) (neg2 b49) b63 (neg2 b47) b62 (neg2 b89) b50
  have b56 : ¬ v 56 := u4x3 h.g0.c141 (neg2 b5) (neg2 b13) (neg2 b52)
  have b53 : ¬ v 53 := u4x3 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b52)
  have b79 : ¬ v 79 := u4x2 h.g7.c1323 b53 b66 b56
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  exact u3x3 h.g8.c1448 b78 b79 b80

theorem d2148 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 30 ∨ ¬ v 64 ∨ v 61 ∨ ¬ v 65 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b15 : v 15 := u4x0 h.g4.c773 b19 (neg2 b64) (neg2 b65)
  have b16 : v 16 := u4x0 h.g4.c799 b19 (neg2 b64) b61
  exact u4x4 h.g1.c295 (neg2 b15) (neg2 b16) (neg2 b29) (neg2 b30)

theorem d2149 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 51 ∨ ¬ v 56 ∨ ¬ v 7 ∨ ¬ v 49 ∨ ¬ v 19 ∨ ¬ v 92 ∨ v 61 ∨ ¬ v 47 ∨ ¬ v 5 ∨ ¬ v 89 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b39 : v 39 := u9x0 (d2142 v h) b72 (neg2 b51) (neg2 b56) b61 (neg2 b49) (neg2 b92) (neg2 b47) b66
  have b37 : ¬ v 37 := u3x0 (d1785 v h) (neg2 b39) (neg2 b7)
  have b38 : ¬ v 38 := u4x2 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b39)
  have b40 : ¬ v 40 := u4x3 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39)
  have b74 : ¬ v 74 := u3x1 h.g7.c1417 (neg2 b89) b38
  have b73 : ¬ v 73 := u4x2 h.g5.c1069 b37 b40 b61
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d2150 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 30 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b37 : v 37 := u2x1 (d1882 v h) (neg2 b72)
  exact u4x4 h.g2.c463 (neg2 b29) (neg2 b30) (neg2 b36) (neg2 b37)

theorem d2151 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 7 ∨ ¬ v 79 ∨ v 72 ∨ ¬ v 49 ∨ ¬ v 19 ∨ ¬ v 92 ∨ v 61 ∨ ¬ v 47 ∨ ¬ v 5 ∨ ¬ v 89 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b54 : ¬ v 54 := u4x2 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b56)
  have b51 : ¬ v 51 := u12x1 (d2149 v h) b72 (neg2 b56) (neg2 b7) (neg2 b49) (neg2 b19) (neg2 b92) b61 (neg2 b47) (neg2 b5) (neg2 b89) b66
  exact u4x4 h.g7.c1285 b51 b54 (neg2 b79) b61

theorem d2152 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 79 ∨ v 72 ∨ ¬ v 49 ∨ ¬ v 19 ∨ v 63 ∨ ¬ v 92 ∨ v 61 ∨ ¬ v 47 ∨ ¬ v 5 ∨ ¬ v 89 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b56 : ¬ v 56 := u12x0 (d2151 v h) (neg2 b7) (neg2 b79) b72 (neg2 b49) (neg2 b19) (neg2 b92) b61 (neg2 b47) (neg2 b5) (neg2 b89) b66
  have b52 : v 52 := u5x0 (d2004 v h) b56 (neg2 b89) b63 b78
  have b53 : v 53 := u4x0 h.g7.c1323 b66 (neg2 b79) b56
  exact u4x4 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b52) (neg2 b53)

theorem d2154 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 56 ∨ v 62 ∨ ¬ v 19 ∨ ¬ v 18 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b54 : v 54 := u4x1 h.g6.c1258 b50 (neg2 b79) b62
  have b53 : v 53 := u4x0 h.g7.c1323 b66 (neg2 b79) b56
  exact u4x4 h.g1.c373 (neg2 b18) (neg2 b19) (neg2 b53) (neg2 b54)

theorem d2155 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 92 ∨ ¬ v 14 ∨ v 61 ∨ v 48 ∨ ¬ v 47 ∨ ¬ v 5 ∨ ¬ v 89 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b63 : ¬ v 63 := u5x0 (d2100 v h) (neg2 b92) (neg2 b18) (neg2 b14) (neg2 b29)
  have b64 : v 64 := u4x2 h.g5.c969 b31 b63 b35
  have b69 : v 69 := u5x3 (d1998 v h) b31 (neg2 b89) b35 b63
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b19 : v 19 := u6x0 (d2148 v h) (neg2 b30) (neg2 b64) b61 (neg2 b65) (neg2 b29)
  have b46 : ¬ v 46 := u4x2 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b47)
  have b49 : v 49 := u4x3 h.g6.c1218 b46 b66 b48
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b11 : ¬ v 11 := u3x0 (d1781 v h) (neg2 b30) (neg2 b34)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b62 : ¬ v 62 := u3x1 h.g8.c1438 (neg2 b92) b7
  have b13 : v 13 := u3x2 (d1854 v h) b7 b11
  have b52 : v 52 := u7x0 (d2096 v h) (neg2 b49) b63 (neg2 b47) b62 (neg2 b89) b50
  have b56 : ¬ v 56 := u4x3 h.g0.c141 (neg2 b5) (neg2 b13) (neg2 b52)
  have b79 : ¬ v 79 := u6x0 (d2154 v h) b56 b62 (neg2 b19) (neg2 b18) (neg2 b29)
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b53 : v 53 := u3x2 h.g8.c1444 (neg2 b92) (neg2 b80)
  have b54 : ¬ v 54 := u4x3 h.g1.c373 (neg2 b18) (neg2 b19) (neg2 b53)
  have b55 : v 55 := u4x2 h.g6.c1262 b50 b54 (neg2 b80)
  have b36 : v 36 := u12x0 (d2138 v h) (neg2 b53) (neg2 b55) (neg2 b13) b61 b62 (neg2 b19) b46 (neg2 b18) (neg2 b92) b48 b66
  have b42 : ¬ v 42 := u3x1 (d1824 v h) (neg2 b36) (neg2 b14)
  have b41 : ¬ v 41 := u4x3 h.g2.c467 (neg2 b29) (neg2 b34) (neg2 b36)
  have b39 : v 39 := u4x0 h.g6.c1110 b66 b41 b42
  have b38 : v 38 := u4x0 h.g5.c1083 b63 b41 b42
  exact u4x4 h.g3.c558 (neg2 b38) (neg2 b39) (neg2 b52) (neg2 b53)

theorem d2156 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 75 ∨ v 48 ∨ ¬ v 47 ∨ ¬ v 5 ∨ ¬ v 89 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b8 : ¬ v 8 := u8x0 (d2147 v h) (neg2 b59) b75 b48 (neg2 b47) (neg2 b5) (neg2 b89) (neg2 b29)
  have b91 : ¬ v 91 := u3x0 h.g8.c1431 (neg2 b59) b8
  have b61 : ¬ v 61 := u4x3 h.g4.c728 b8 b66 (neg2 b59)
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b63 : ¬ v 63 := u5x0 (d2100 v h) (neg2 b92) (neg2 b18) (neg2 b14) (neg2 b29)
  have b69 : v 69 := u5x3 (d1998 v h) b31 (neg2 b89) b35 b63
  have b64 : v 64 := u4x2 h.g5.c969 b31 b63 b35
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b19 : v 19 := u6x0 (d2148 v h) (neg2 b30) (neg2 b64) b61 (neg2 b65) (neg2 b29)
  have b46 : ¬ v 46 := u4x2 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b47)
  have b49 : v 49 := u4x3 h.g6.c1218 b46 b66 b48
  have b72 : ¬ v 72 := u3x0 (d2150 v h) (neg2 b30) (neg2 b29)
  have b7 : v 7 := u9x0 (d2155 v h) (neg2 b92) (neg2 b14) b61 b48 (neg2 b47) (neg2 b5) (neg2 b89) (neg2 b29)
  have b79 : ¬ v 79 := u12x1 (d2152 v h) (neg2 b7) b72 (neg2 b49) (neg2 b19) b63 (neg2 b92) b61 (neg2 b47) (neg2 b5) (neg2 b89) (neg2 b29)
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b52 : v 52 := u3x2 h.g7.c1419 (neg2 b89) (neg2 b80)
  have b53 : v 53 := u3x2 h.g8.c1444 (neg2 b92) (neg2 b80)
  exact u4x4 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b52) (neg2 b53)

theorem d2157 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 7 ∨ ¬ v 92 ∨ ¬ v 5 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b52 : v 52 := u3x2 h.g7.c1419 (neg2 b89) (neg2 b80)
  have b53 : v 53 := u3x2 h.g8.c1444 (neg2 b92) (neg2 b80)
  exact u4x4 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b52) (neg2 b53)

theorem d2158 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 49 ∨ ¬ v 92 ∨ v 61 ∨ ¬ v 19 ∨ v 59 ∨ ¬ v 47 ∨ ¬ v 5 ∨ ¬ v 89 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b63 : ¬ v 63 := u2x0 (d1879 v h) b16
  have b80 : ¬ v 80 := u5x0 (d2157 v h) (neg2 b7) (neg2 b92) (neg2 b5) (neg2 b89)
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b72 : v 72 := u12x2 (d2152 v h) (neg2 b7) (neg2 b79) (neg2 b49) (neg2 b19) b63 (neg2 b92) b61 (neg2 b47) (neg2 b5) (neg2 b89) (neg2 b29)
  have b30 : ¬ v 30 := u3x1 (d2150 v h) (neg2 b72) (neg2 b29)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b33 : v 33 := u4x1 h.g5.c958 b30 b59 b61
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  exact u4x4 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b47) (neg2 b49)

theorem d2159 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 62 ∨ ¬ v 49 ∨ ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 47 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b54 : v 54 := u4x1 h.g6.c1258 b50 (neg2 b79) b62
  have b56 : v 56 := u6x1 (d2154 v h) (neg2 b79) b62 (neg2 b19) (neg2 b18) (neg2 b29)
  exact u4x4 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b54) (neg2 b56)

theorem d2160 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 61 ∨ ¬ v 19 ∨ v 59 ∨ v 48 ∨ ¬ v 47 ∨ ¬ v 5 ∨ ¬ v 89 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b46 : ¬ v 46 := u4x2 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b47)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b49 : v 49 := u4x3 h.g6.c1218 b46 b66 b48
  have b26 : v 26 := u4x1 h.g4.c877 b23 b59 b61
  have b7 : ¬ v 7 := u10x0 (d2158 v h) (neg2 b49) (neg2 b92) b61 (neg2 b19) b59 (neg2 b47) (neg2 b5) (neg2 b89) (neg2 b29)
  have b62 : ¬ v 62 := u3x1 h.g8.c1438 (neg2 b92) b7
  have b79 : ¬ v 79 := u7x0 (d2159 v h) b62 (neg2 b49) (neg2 b18) (neg2 b19) (neg2 b47) (neg2 b29)
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b52 : v 52 := u3x2 h.g7.c1419 (neg2 b89) (neg2 b80)
  have b51 : ¬ v 51 := u3x2 (d1796 v h) (neg2 b5) (neg2 b52)
  have b54 : ¬ v 54 := u4x3 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b52)
  exact u4x4 h.g6.c1282 b51 b54 b59 b61

theorem d2161 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 60 ∨ ¬ v 91 ∨ ¬ v 19 ∨ v 75 ∨ ¬ v 47 ∨ ¬ v 89 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b54 : v 54 := u4x1 (d1672 v h) b50 b79 b60
  have b52 : v 52 := u3x2 h.g7.c1419 (neg2 b89) (neg2 b80)
  have b45 : ¬ v 45 := u4x0 h.g3.c580 (neg2 b47) (neg2 b52) (neg2 b54)
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b18 : ¬ v 18 := u4x0 h.g1.c352 (neg2 b19) (neg2 b46) (neg2 b47)
  have b53 : ¬ v 53 := u4x2 h.g3.c583 (neg2 b46) (neg2 b47) (neg2 b54)
  have b20 : v 20 := u4x2 h.g4.c812 b18 b66 (neg2 b65)
  have b55 : v 55 := u4x2 h.g7.c1325 b53 b66 (neg2 b80)
  exact u4x4 h.g1.c376 (neg2 b19) (neg2 b20) (neg2 b54) (neg2 b55)

theorem d2162 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 18 ∨ ¬ v 53 ∨ ¬ v 79 ∨ v 7 ∨ v 8 ∨ ¬ v 67 ∨ v 61 ∨ v 48 ∨ ¬ v 47 ∨ ¬ v 5 ∨ ¬ v 89 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b20 : v 20 := u4x2 h.g4.c812 b18 b66 (neg2 b65)
  have b64 : ¬ v 64 := u4x2 h.g4.c809 b18 b66 (neg2 b65)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b54 : ¬ v 54 := u4x3 h.g3.c583 (neg2 b46) (neg2 b47) (neg2 b53)
  have b62 : v 62 := u4x3 h.g6.c1258 b50 b54 (neg2 b79)
  have b56 : v 56 := u4x3 h.g6.c1260 b50 b54 (neg2 b79)
  have b11 : v 11 := u3x2 (d1853 v h) (neg2 b62) b7
  have b49 : ¬ v 49 := u4x1 h.g3.c585 (neg2 b46) (neg2 b53) (neg2 b56)
  have b16 : ¬ v 16 := u3x2 (d1769 v h) (neg2 b20) (neg2 b11)
  have b63 : ¬ v 63 := u2x0 (d1879 v h) b16
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  have b35 : v 35 := u4x3 h.g5.c969 b31 b63 b64
  have b24 : ¬ v 24 := u6x1 (d2129 v h) (neg2 b5) b48 (neg2 b67) (neg2 b45) b61
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b32 : ¬ v 32 := u4x0 h.g3.c522 (neg2 b35) (neg2 b53) (neg2 b56)
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b34 : v 34 := u4x2 h.g5.c1000 b32 b66 b68
  exact u3x3 (d1817 v h) (neg2 b34) (neg2 b12) (neg2 b29)

theorem d2163 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 91 ∨ v 75 ∨ v 48 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b77 : ¬ v 77 := u4x3 h.g6.c1217 b46 b66 b48
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d2164 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 61 ∨ ¬ v 19 ∨ v 75 ∨ v 48 ∨ ¬ v 47 ∨ ¬ v 5 ∨ ¬ v 89 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b59 : ¬ v 59 := u7x0 (d2156 v h) b75 b48 (neg2 b47) (neg2 b5) (neg2 b89) (neg2 b29)
  have b92 : ¬ v 92 := u9x0 (d2160 v h) b61 (neg2 b19) b59 b48 (neg2 b47) (neg2 b5) (neg2 b89) (neg2 b29)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b18 : ¬ v 18 := u4x0 h.g1.c352 (neg2 b19) (neg2 b46) (neg2 b47)
  have b8 : ¬ v 8 := u7x1 (d2135 v h) (neg2 b91) b75 b48 (neg2 b47) (neg2 b89) (neg2 b29)
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b60 : ¬ v 60 := u3x1 h.g8.c1430 (neg2 b91) b7
  have b79 : v 79 := u8x0 (d2161 v h) b60 (neg2 b91) (neg2 b19) b75 (neg2 b47) (neg2 b89) (neg2 b29)
  have b53 : v 53 := u3x2 h.g8.c1436 (neg2 b91) (neg2 b79)
  exact u13x13 (d2162 v h) (neg2 b46) b18 (neg2 b53) (neg2 b79) b7 b8 (neg2 b67) b61 b48 (neg2 b47) (neg2 b5) (neg2 b89) (neg2 b29)

theorem d2165 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 46 ∨ ¬ v 47 ∨ v 18 ∨ ¬ v 29 ∨ ¬ v 79 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b44 : ¬ v 44 := u3x0 (d1791 v h) (neg2 b7) (neg2 b46)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b64 : ¬ v 64 := u4x2 h.g4.c809 b18 b66 (neg2 b65)
  have b20 : v 20 := u4x2 h.g4.c812 b18 b66 (neg2 b65)
  have b92 : ¬ v 92 := u3x0 h.g8.c1440 (neg2 b65) b18
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b53 : v 53 := u3x2 h.g8.c1436 (neg2 b91) (neg2 b79)
  have b51 : ¬ v 51 := u3x0 (d1797 v h) (neg2 b7) (neg2 b53)
  have b54 : ¬ v 54 := u4x3 h.g3.c583 (neg2 b46) (neg2 b47) (neg2 b53)
  have b62 : v 62 := u4x3 h.g6.c1258 b50 b54 (neg2 b79)
  have b56 : v 56 := u4x3 h.g6.c1260 b50 b54 (neg2 b79)
  have b61 : v 61 := u4x3 h.g7.c1285 b51 b54 (neg2 b79)
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  have b49 : ¬ v 49 := u4x1 h.g3.c585 (neg2 b46) (neg2 b53) (neg2 b56)
  have b6 : v 6 := u3x2 (d1856 v h) (neg2 b61) b64
  have b45 : ¬ v 45 := u4x2 h.g0.c117 (neg2 b5) (neg2 b7) (neg2 b46)
  have b63 : v 63 := u5x4 (d2007 v h) b45 b75 b49 (neg2 b89)
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  exact u3x3 (d1805 v h) (neg2 b20) (neg2 b12) (neg2 b15)

theorem d2166 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ ¬ v 62 ∨ v 54 ∨ ¬ v 53 ∨ v 89 ∨ v 18 ∨ ¬ v 79 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b51 : ¬ v 51 := u3x0 (d1797 v h) (neg2 b7) (neg2 b53)
  have b61 : v 61 := u4x3 h.g7.c1285 b51 b54 (neg2 b79)
  have b88 : ¬ v 88 := u2x0 h.g7.c1404 b64
  have b5 : v 5 := u3x0 (d1838 v h) (neg2 b62) b64
  have b6 : v 6 := u3x2 (d1856 v h) (neg2 b61) b64
  have b87 : v 87 := u3x0 h.g7.c1395 b88 b89
  have b52 : ¬ v 52 := u4x2 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b53)
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b63 : v 63 := u2x1 h.g7.c1396 (neg2 b87)
  have b65 : v 65 := u4x3 h.g7.c1312 b52 b54 (neg2 b79)
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b20 : v 20 := u4x2 h.g4.c821 b18 (neg2 b63) (neg2 b65)
  exact u3x3 (d1805 v h) (neg2 b20) (neg2 b12) (neg2 b15)

theorem d2167 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 46 ∨ ¬ v 47 ∨ v 18 ∨ ¬ v 29 ∨ ¬ v 79 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b89 : ¬ v 89 := u7x0 (d2165 v h) (neg2 b46) (neg2 b47) b18 (neg2 b29) (neg2 b79) (neg2 b7)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b51 : ¬ v 51 := u3x0 (d1797 v h) (neg2 b7) (neg2 b53)
  have b54 : ¬ v 54 := u4x3 h.g3.c583 (neg2 b46) (neg2 b47) (neg2 b53)
  have b62 : v 62 := u4x3 h.g6.c1258 b50 b54 (neg2 b79)
  have b61 : v 61 := u4x3 h.g7.c1285 b51 b54 (neg2 b79)
  have b64 : v 64 := u8x0 (d2166 v h) (neg2 b62) b54 (neg2 b53) b89 b18 (neg2 b79) (neg2 b7)
  have b65 : ¬ v 65 := u4x3 h.g4.c809 b18 b66 (neg2 b64)
  have b91 : ¬ v 91 := u3x0 h.g8.c1432 (neg2 b64) b18
  have b52 : v 52 := u4x0 h.g7.c1312 b54 (neg2 b79) b65
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b5 : ¬ v 5 := u4x0 h.g0.c138 (neg2 b7) (neg2 b52) (neg2 b53)
  have b8 : v 8 := u3x2 h.g8.c1439 (neg2 b92) (neg2 b61)
  have b87 : ¬ v 87 := u2x0 (d1885 v h) b5
  have b60 : ¬ v 60 := u3x2 (d1841 v h) b5 (neg2 b62)
  have b6 : ¬ v 6 := u4x0 h.g1.c264 (neg2 b8) (neg2 b52) (neg2 b53)
  have b59 : v 59 := u7x1 (d1478 v h) (neg2 b8) (neg2 b53) b54 b60 (neg2 b7) b51
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  exact u3x3 h.g7.c1406 (neg2 b88) (neg2 b59) b6

theorem d2168 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 70 ∨ ¬ v 11 ∨ v 65 ∨ ¬ v 92 ∨ ¬ v 46 ∨ ¬ v 29 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b63 : v 63 := u6x3 (d1539 v h) (neg2 b46) (neg2 b11) b65 (neg2 b7) (neg2 b8)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  exact u3x3 (d1682 v h) (neg2 b69) (neg2 b16) (neg2 b15)

theorem d2169 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 8 ∨ v 70 ∨ ¬ v 21 ∨ v 60 ∨ ¬ v 92 ∨ ¬ v 46 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b14 : ¬ v 14 := u3x1 (d1806 v h) (neg2 b21) (neg2 b15)
  have b69 : ¬ v 69 := u3x0 (d1682 v h) (neg2 b16) (neg2 b15)
  have b59 : ¬ v 59 := u3x0 (d1869 v h) b14 b8
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b33 : v 33 := u6x0 (d1681 v h) b70 b59 (neg2 b16) (neg2 b15) b60
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  exact u4x4 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b46) (neg2 b47)

theorem d2170 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 46 ∨ ¬ v 47 ∨ v 18 ∨ ¬ v 29 ∨ ¬ v 79 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b53 : ¬ v 53 := u7x0 (d2167 v h) (neg2 b46) (neg2 b47) b18 (neg2 b29) (neg2 b79) (neg2 b7)
  have b91 : ¬ v 91 := u3x0 h.g8.c1436 (neg2 b79) b53
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b56 : v 56 := u4x3 h.g7.c1323 b53 b66 (neg2 b79)
  have b89 : ¬ v 89 := u7x0 (d2165 v h) (neg2 b46) (neg2 b47) b18 (neg2 b29) (neg2 b79) (neg2 b7)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 (d1885 v h) b5
  have b64 : v 64 := u3x2 (d1837 v h) b5 b65
  have b11 : v 11 := u3x1 (d1843 v h) b5 b65
  have b60 : ¬ v 60 := u3x1 (d1840 v h) b5 b65
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b21 : v 21 := u4x3 h.g4.c810 b18 b66 (neg2 b64)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b52 : v 52 := u3x2 h.g7.c1411 (neg2 b88) (neg2 b79)
  have b8 : ¬ v 8 := u8x0 (d2168 v h) b70 (neg2 b11) b65 (neg2 b92) (neg2 b46) (neg2 b29) (neg2 b7)
  have b63 : ¬ v 63 := u8x0 (d2169 v h) b8 b70 (neg2 b21) b60 (neg2 b92) (neg2 b46) (neg2 b47)
  have b34 : v 34 := u4x2 h.g5.c973 b31 b63 b65
  have b12 : ¬ v 12 := u3x1 (d1817 v h) (neg2 b34) (neg2 b29)
  have b6 : v 6 := u3x2 (d1861 v h) b12 b65
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  exact u4x4 h.g1.c267 (neg2 b6) (neg2 b14) (neg2 b52) (neg2 b56)

theorem d2171 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 92 ∨ ¬ v 88 ∨ v 65 ∨ v 8 ∨ ¬ v 5 ∨ ¬ v 46 ∨ ¬ v 29 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b45 : ¬ v 45 := u4x2 h.g0.c117 (neg2 b5) (neg2 b7) (neg2 b46)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b34 : v 34 := u4x2 h.g5.c973 b31 b63 b65
  have b48 : v 48 := u4x2 h.g6.c1189 b45 b63 b65
  have b12 : ¬ v 12 := u3x1 (d1817 v h) (neg2 b34) (neg2 b29)
  have b32 : ¬ v 32 := u4x0 h.g2.c500 (neg2 b34) (neg2 b46) (neg2 b48)
  have b6 : v 6 := u3x2 (d1861 v h) b12 b65
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b73 : ¬ v 73 := u7x0 (d1619 v h) (neg2 b6) (neg2 b14) (neg2 b7) (neg2 b5) (neg2 b88) b66
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b72 : ¬ v 72 := u3x0 (d2150 v h) (neg2 b30) (neg2 b29)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b39 : v 39 := u3x2 h.g8.c1442 (neg2 b92) (neg2 b74)
  have b41 : ¬ v 41 := u4x1 h.g3.c542 (neg2 b39) (neg2 b46) (neg2 b48)
  have b38 : ¬ v 38 := u4x2 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b39)
  exact u4x4 h.g5.c1081 b38 b63 b41 b65

theorem d2173 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 32 ∨ v 61 ∨ v 30 ∨ v 44 ∨ ¬ v 46 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u4x1 h.g5.c958 b30 b59 b61
  have b47 : v 47 := u4x1 h.g6.c1174 b44 b59 b61
  exact u4x4 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b46) (neg2 b47)

theorem d2175 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 15 ∨ v 8 ∨ v 18 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g1.c300 (neg2 b15) (neg2 b29) (neg2 b35)
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b20 : v 20 := u4x2 h.g4.c813 b18 b66 b21
  exact u3x3 (d1805 v h) (neg2 b20) (neg2 b12) (neg2 b15)

theorem d2176 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 48 ∨ ¬ v 47 ∨ ¬ v 46 ∨ v 62 ∨ ¬ v 18 ∨ ¬ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : ¬ v 36 := u4x2 h.g1.c318 (neg2 b15) (neg2 b18) (neg2 b39)
  have b41 : ¬ v 41 := u4x1 h.g3.c542 (neg2 b39) (neg2 b46) (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g3.c541 (neg2 b39) (neg2 b46) (neg2 b47)
  exact u4x4 h.g5.c1045 b36 b40 b41 b62

theorem d2177 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 33 ∨ v 62 ∨ ¬ v 92 ∨ ¬ v 35 ∨ v 72 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b42 : v 42 := u4x3 h.g6.c1107 b39 b66 (neg2 b73)
  have b36 : ¬ v 36 := u4x2 h.g2.c468 (neg2 b29) (neg2 b35) (neg2 b42)
  have b40 : ¬ v 40 := u4x2 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b42)
  exact u4x4 h.g5.c1042 b36 b40 (neg2 b73) b62

theorem d2178 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ v 62 ∨ ¬ v 92 ∨ ¬ v 46 ∨ ¬ v 35 ∨ ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b59 : ¬ v 59 := u3x0 (d1869 v h) b14 b8
  have b19 : ¬ v 19 := u4x1 h.g1.c352 (neg2 b18) (neg2 b46) (neg2 b47)
  have b16 : v 16 := u4x0 h.g4.c796 b19 b59 b61
  have b30 : ¬ v 30 := u4x3 h.g1.c295 (neg2 b15) (neg2 b16) (neg2 b29)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b33 : v 33 := u4x1 h.g5.c958 b30 b59 b61
  have b39 : v 39 := u7x0 (d2177 v h) (neg2 b33) b62 (neg2 b92) (neg2 b35) b72 (neg2 b29)
  have b37 : ¬ v 37 := u4x2 h.g1.c323 (neg2 b16) (neg2 b18) (neg2 b39)
  have b40 : ¬ v 40 := u4x1 h.g3.c541 (neg2 b39) (neg2 b46) (neg2 b47)
  exact u4x4 h.g5.c1066 b37 b40 b59 b61

theorem d2179 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 46 ∨ v 7 ∨ ¬ v 35 ∨ ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b43 : ¬ v 43 := u4x2 h.g1.c339 (neg2 b15) (neg2 b18) (neg2 b46)
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b59 : ¬ v 59 := u3x0 (d1869 v h) b14 b8
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b62 : ¬ v 62 := u3x1 h.g8.c1438 (neg2 b92) b7
  have b47 : ¬ v 47 := u8x0 (d2178 v h) b62 (neg2 b92) (neg2 b46) (neg2 b35) (neg2 b15) (neg2 b18) (neg2 b29)
  have b44 : v 44 := u4x0 h.g6.c1174 b47 b59 b61
  have b60 : v 60 := u4x2 h.g6.c1147 b43 b47 b62
  have b16 : ¬ v 16 := u4x0 h.g1.c344 (neg2 b18) (neg2 b44) (neg2 b46)
  have b13 : v 13 := u4x3 h.g3.c648 b7 b66 (neg2 b60)
  have b19 : v 19 := u4x1 h.g4.c796 b16 b59 b61
  have b30 : ¬ v 30 := u3x1 (d1782 v h) (neg2 b13) (neg2 b35)
  have b33 : ¬ v 33 := u4x3 h.g1.c298 (neg2 b15) (neg2 b19) (neg2 b29)
  exact u4x4 h.g5.c958 b30 b33 b59 b61

theorem d2182 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 45 ∨ ¬ v 88 ∨ ¬ v 91 ∨ ¬ v 46 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b52 : v 52 := u3x2 h.g7.c1411 (neg2 b88) (neg2 b79)
  have b53 : v 53 := u3x2 h.g8.c1436 (neg2 b91) (neg2 b79)
  exact u4x4 h.g3.c579 (neg2 b45) (neg2 b46) (neg2 b52) (neg2 b53)

theorem d2183 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 42 ∨ ¬ v 40 ∨ v 39 ∨ v 60 ∨ ¬ v 19 ∨ ¬ v 18 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b54 : v 54 := u4x1 (d1672 v h) b50 b79 b60
  have b53 : ¬ v 53 := u4x2 h.g1.c373 (neg2 b18) (neg2 b19) (neg2 b54)
  exact u7x7 (d1606 v h) b66 (neg2 b80) b53 (neg2 b54) (neg2 b40) b42 b39

theorem d2184 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 91 ∨ ¬ v 49 ∨ ¬ v 19 ∨ ¬ v 46 ∨ ¬ v 18 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b53 : v 53 := u3x2 h.g8.c1436 (neg2 b91) (neg2 b79)
  have b54 : ¬ v 54 := u4x3 h.g1.c373 (neg2 b18) (neg2 b19) (neg2 b53)
  have b56 : ¬ v 56 := u4x3 h.g3.c585 (neg2 b46) (neg2 b49) (neg2 b53)
  exact u4x4 h.g6.c1260 b50 b54 (neg2 b79) b56

theorem d2185 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 39 ∨ v 60 ∨ ¬ v 19 ∨ ¬ v 55 ∨ v 79 ∨ ¬ v 91 ∨ ¬ v 46 ∨ ¬ v 18 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b73 : ¬ v 73 := u3x1 h.g8.c1434 (neg2 b91) b39
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b54 : v 54 := u4x1 (d1672 v h) b50 b79 b60
  have b47 : ¬ v 47 := u4x3 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b46)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b42 : v 42 := u8x1 (d2183 v h) b79 (neg2 b40) b39 b60 (neg2 b19) (neg2 b18) (neg2 b29)
  have b41 : ¬ v 41 := u4x1 h.g3.c565 (neg2 b40) (neg2 b54) (neg2 b55)
  have b74 : ¬ v 74 := u4x3 h.g6.c1109 b39 b66 b41
  have b72 : v 72 := u3x0 h.g8.c1446 b73 b74
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b37 : v 37 := u2x1 (d1882 v h) (neg2 b72)
  have b30 : ¬ v 30 := u3x1 (d2150 v h) (neg2 b72) (neg2 b29)
  have b35 : ¬ v 35 := u4x1 h.g2.c468 (neg2 b29) (neg2 b36) (neg2 b42)
  have b14 : ¬ v 14 := u3x2 (d1824 v h) (neg2 b36) (neg2 b42)
  have b33 : ¬ v 33 := u4x1 h.g2.c466 (neg2 b29) (neg2 b36) (neg2 b40)
  have b63 : ¬ v 63 := u3x0 (d1572 v h) (neg2 b37) (neg2 b36)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b59 : v 59 := u4x2 h.g5.c960 b30 b33 b35
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b6 : v 6 := u4x0 h.g3.c702 b63 (neg2 b59) b14
  have b89 : ¬ v 89 := u5x1 (d1998 v h) b31 b35 b69 b63
  have b8 : v 8 := u3x2 h.g8.c1431 (neg2 b91) (neg2 b59)
  have b45 : ¬ v 45 := u4x2 h.g1.c243 (neg2 b6) (neg2 b8) (neg2 b46)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b43 : ¬ v 43 := u3x0 (d1827 v h) (neg2 b46) (neg2 b8)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  exact u4x4 (d2033 v h) b43 b60 b76 b47

theorem d2186 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 43 ∨ v 60 ∨ v 47 ∨ ¬ v 55 ∨ ¬ v 80 ∨ ¬ v 46 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  have b62 : v 62 := u4x3 h.g6.c1147 b43 b47 b60
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  have b52 : v 52 := u3x2 h.g7.c1419 (neg2 b89) (neg2 b80)
  have b11 : ¬ v 11 := u4x1 h.g0.c140 (neg2 b5) (neg2 b52) (neg2 b55)
  have b7 : v 7 := u3x1 (d1853 v h) (neg2 b62) b11
  have b44 : ¬ v 44 := u3x0 (d1791 v h) (neg2 b7) (neg2 b46)
  have b8 : ¬ v 8 := u8x0 (d1509 v h) (neg2 b76) (neg2 b7) (neg2 b62) b60 (neg2 b46) b44 (neg2 b18)
  have b61 : v 61 := u4x3 h.g6.c1177 b44 b47 (neg2 b76)
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b6 : v 6 := u3x2 h.g7.c1414 (neg2 b89) (neg2 b61)
  exact u4x4 h.g1.c266 (neg2 b6) (neg2 b12) (neg2 b52) (neg2 b55)

theorem d2188 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 40 ∨ v 73 ∨ v 39 ∨ v 70 ∨ v 32 ∨ ¬ v 29 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b71 : ¬ v 71 := u4x3 h.g5.c1001 b32 b66 b34
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b72 : ¬ v 72 := u3x0 (d2150 v h) (neg2 b30) (neg2 b29)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b41 : v 41 := u4x2 h.g6.c1109 b39 b66 (neg2 b74)
  have b36 : v 36 := u4x0 h.g5.c1040 b40 b60 (neg2 b74)
  exact u3x3 (d1823 v h) (neg2 b41) (neg2 b12) (neg2 b36)

theorem d2190 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 47 ∨ ¬ v 43 ∨ v 33 ∨ ¬ v 29 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b44 : v 44 := u4x0 h.g6.c1174 b47 b59 b61
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  exact u4x4 h.g2.c484 (neg2 b29) (neg2 b30) (neg2 b43) (neg2 b44)

theorem d2195 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 72 ∨ ¬ v 48 ∨ ¬ v 47 ∨ v 32 ∨ ¬ v 12 ∨ ¬ v 29 ∨ ¬ v 91 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b73 : ¬ v 73 := u3x1 h.g8.c1434 (neg2 b91) b39
  have b40 : v 40 := u8x1 (d2188 v h) (neg2 b12) b73 b39 b70 b32 (neg2 b29) b60
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b41 : ¬ v 41 := u4x1 h.g3.c544 (neg2 b40) (neg2 b47) (neg2 b48)
  exact u4x4 h.g6.c1109 b39 b66 b41 (neg2 b74)

theorem d2200 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 15 ∨ v 63 ∨ ¬ v 29 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b64 : ¬ v 64 := u3x1 h.g8.c1432 (neg2 b91) b18
  have b69 : ¬ v 69 := u6x4 (d1709 v h) b64 (neg2 b91) b32 b63 (neg2 b29)
  have b71 : ¬ v 71 := u4x3 h.g5.c968 b31 b63 b64
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d2204 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 18 ∨ ¬ v 53 ∨ ¬ v 56 ∨ ¬ v 19 ∨ ¬ v 12 ∨ ¬ v 29 ∨ ¬ v 30 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b40 : ¬ v 40 := u4x3 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39)
  have b42 : ¬ v 42 := u4x1 h.g3.c564 (neg2 b39) (neg2 b53) (neg2 b56)
  have b36 : v 36 := u4x0 h.g5.c1041 b40 b60 b42
  have b37 : ¬ v 37 := u4x3 h.g2.c463 (neg2 b29) (neg2 b30) (neg2 b36)
  have b41 : ¬ v 41 := u3x0 (d1823 v h) (neg2 b12) (neg2 b36)
  exact u4x4 h.g5.c1074 b37 b40 b41 b42

theorem d2205 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 76 ∨ v 39 ∨ v 32 ∨ ¬ v 12 ∨ v 72 ∨ ¬ v 29 ∨ ¬ v 91 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b43 : ¬ v 43 := u3x1 (d1829 v h) (neg2 b48) (neg2 b12)
  have b47 : ¬ v 47 := u9x3 (d2195 v h) b39 b72 (neg2 b48) b32 (neg2 b12) (neg2 b29) (neg2 b91) b60
  exact u4x4 (d2033 v h) b43 b60 b76 b47

theorem d2206 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 54 ∨ ¬ v 19 ∨ ¬ v 12 ∨ ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 91 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b56 : v 56 := u4x3 h.g6.c1257 b50 b54 b60
  have b79 : v 79 := u4x2 (d1672 v h) b50 b54 b60
  have b53 : v 53 := u3x2 h.g8.c1436 (neg2 b91) (neg2 b79)
  have b63 : ¬ v 63 := u3x0 (d2061 v h) (neg2 b30) (neg2 b29)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b35 : v 35 := u4x3 h.g5.c975 b31 b63 b34
  have b32 : ¬ v 32 := u4x0 h.g3.c522 (neg2 b35) (neg2 b53) (neg2 b56)
  have b71 : ¬ v 71 := u4x3 h.g5.c974 b31 b63 b34
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b64 : v 64 := u6x0 (d1709 v h) (neg2 b91) b32 b63 (neg2 b69) (neg2 b29)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b39 : ¬ v 39 := u9x0 (d2204 v h) (neg2 b18) (neg2 b53) (neg2 b56) (neg2 b19) (neg2 b12) (neg2 b29) (neg2 b30) b60
  have b72 : ¬ v 72 := u3x0 (d2150 v h) (neg2 b30) (neg2 b29)
  have b75 : ¬ v 75 := u3x0 (d1712 v h) (neg2 b30) (neg2 b29)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b48 : ¬ v 48 := u9x0 (d2205 v h) b76 b39 b32 (neg2 b12) b72 (neg2 b29) (neg2 b91) b60
  have b46 : v 46 := u4x0 h.g6.c1217 b66 b48 (neg2 b77)
  have b47 : ¬ v 47 := u4x3 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b46)
  have b43 : v 43 := u4x0 (d2033 v h) b60 b76 b47
  have b44 : v 44 := u4x0 h.g6.c1181 b47 b48 (neg2 b77)
  exact u4x4 h.g2.c484 (neg2 b29) (neg2 b30) (neg2 b43) (neg2 b44)

theorem d2207 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 19 ∨ ¬ v 12 ∨ ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 91 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b63 : ¬ v 63 := u3x0 (d2061 v h) (neg2 b30) (neg2 b29)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b35 : v 35 := u4x3 h.g5.c975 b31 b63 b34
  have b71 : ¬ v 71 := u4x3 h.g5.c974 b31 b63 b34
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b56 : v 56 := u4x3 h.g6.c1257 b50 b54 b60
  have b79 : v 79 := u4x2 (d1672 v h) b50 b54 b60
  have b53 : v 53 := u3x2 h.g8.c1436 (neg2 b91) (neg2 b79)
  have b32 : ¬ v 32 := u4x0 h.g3.c522 (neg2 b35) (neg2 b53) (neg2 b56)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b64 : v 64 := u6x0 (d1709 v h) (neg2 b91) b32 b63 (neg2 b69) (neg2 b29)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b76 : v 76 := u8x0 (d2206 v h) b54 (neg2 b19) (neg2 b12) (neg2 b29) (neg2 b30) (neg2 b91) b60
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b47 : ¬ v 47 := u4x3 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b46)
  have b49 : ¬ v 49 := u7x2 (d2184 v h) (neg2 b79) (neg2 b91) (neg2 b19) (neg2 b46) (neg2 b18) b50
  have b44 : v 44 := u6x1 (d1710 v h) (neg2 b76) b47 (neg2 b56) (neg2 b53) (neg2 b91)
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  exact u4x4 h.g2.c484 (neg2 b29) (neg2 b30) (neg2 b43) (neg2 b44)

theorem d2208 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 46 ∨ v 47 ∨ ¬ v 35 ∨ ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : ¬ v 8 := u3x2 (d1827 v h) (neg2 b43) (neg2 b46)
  have b49 : ¬ v 49 := u4x3 h.g2.c489 (neg2 b29) (neg2 b35) (neg2 b43)
  have b44 : ¬ v 44 := u4x3 h.g2.c484 (neg2 b29) (neg2 b30) (neg2 b43)
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  exact u4x4 h.g6.c1176 b44 b47 b59 b49

theorem d2209 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 46 ∨ v 32 ∨ ¬ v 55 ∨ v 79 ∨ ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 12 ∨ ¬ v 29 ∨ ¬ v 91 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b73 : ¬ v 73 := u3x1 h.g8.c1434 (neg2 b91) b39
  have b40 : ¬ v 40 := u10x0 (d2185 v h) b39 b60 (neg2 b19) (neg2 b55) b79 (neg2 b91) (neg2 b46) (neg2 b18) (neg2 b29)
  exact u8x8 (d2188 v h) (neg2 b12) b40 b73 b39 b70 b32 (neg2 b29) b60

theorem d2210 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 32 ∨ v 47 ∨ ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 12 ∨ ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 91 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b54 : v 54 := u7x0 (d2207 v h) (neg2 b19) (neg2 b12) (neg2 b29) (neg2 b30) (neg2 b91) b60
  have b53 : ¬ v 53 := u4x2 h.g1.c373 (neg2 b18) (neg2 b19) (neg2 b54)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b79 : ¬ v 79 := u3x1 h.g8.c1436 (neg2 b91) b53
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b55 : v 55 := u4x2 h.g7.c1325 b53 b66 (neg2 b80)
  have b63 : ¬ v 63 := u3x0 (d2061 v h) (neg2 b30) (neg2 b29)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b35 : v 35 := u4x3 h.g5.c975 b31 b63 b34
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b43 : ¬ v 43 := u7x0 (d2208 v h) (neg2 b46) b47 (neg2 b35) (neg2 b29) (neg2 b30) (neg2 b91)
  have b49 : v 49 := u4x3 h.g6.c1149 b43 b47 b60
  have b89 : ¬ v 89 := u8x0 (d2186 v h) b43 b60 b47 (neg2 b55) (neg2 b80) (neg2 b46) (neg2 b18)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b45 : v 45 := u3x2 h.g7.c1410 (neg2 b88) (neg2 b76)
  have b39 : v 39 := u11x0 (d2209 v h) (neg2 b46) b32 (neg2 b55) b79 (neg2 b18) (neg2 b19) (neg2 b12) (neg2 b29) (neg2 b91) b60
  have b40 : ¬ v 40 := u4x3 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39)
  have b42 : ¬ v 42 := u4x1 h.g3.c543 (neg2 b39) (neg2 b46) (neg2 b49)
  have b38 : ¬ v 38 := u4x0 h.g3.c537 (neg2 b39) (neg2 b45) (neg2 b46)
  have b36 : v 36 := u4x0 h.g5.c1041 b40 b60 b42
  have b41 : v 41 := u4x2 h.g5.c1083 b38 b63 b42
  exact u3x3 (d1823 v h) (neg2 b41) (neg2 b12) (neg2 b36)

end Cached8101.ThreeBackup
