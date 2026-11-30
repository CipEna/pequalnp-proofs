import PEqualNP.Research.L_meta_8101.L_meta_8101_ThreeRup01

namespace Cached8101.ThreeBackup

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d2211 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 47 ∨ ¬ v 12 ∨ ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 91 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b63 : ¬ v 63 := u3x0 (d2061 v h) (neg2 b30) (neg2 b29)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b35 : v 35 := u4x3 h.g5.c975 b31 b63 b34
  have b75 : ¬ v 75 := u3x0 (d1712 v h) (neg2 b30) (neg2 b29)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b43 : v 43 := u4x0 (d2033 v h) b60 b76 b47
  have b48 : ¬ v 48 := u3x0 (d1829 v h) (neg2 b43) (neg2 b12)
  have b46 : ¬ v 46 := u7x1 (d2208 v h) (neg2 b43) b47 (neg2 b35) (neg2 b29) (neg2 b30) (neg2 b91)
  exact u4x4 h.g6.c1217 b46 b66 b48 (neg2 b77)

theorem d2212 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 12 ∨ ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 91 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : ¬ v 63 := u3x0 (d2061 v h) (neg2 b30) (neg2 b29)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b35 : v 35 := u4x3 h.g5.c975 b31 b63 b34
  have b76 : v 76 := u7x0 (d2211 v h) b47 (neg2 b12) (neg2 b29) (neg2 b30) (neg2 b91) b60
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b32 : v 32 := u10x1 (d2210 v h) (neg2 b76) b47 (neg2 b18) (neg2 b19) (neg2 b12) (neg2 b29) (neg2 b30) (neg2 b91) b60
  have b43 : ¬ v 43 := u7x0 (d2208 v h) (neg2 b46) b47 (neg2 b35) (neg2 b29) (neg2 b30) (neg2 b91)
  have b49 : ¬ v 49 := u4x3 h.g2.c501 (neg2 b32) (neg2 b35) (neg2 b46)
  exact u4x4 h.g6.c1149 b43 b47 b60 b49

theorem d2213 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 12 ∨ ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 91 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b54 : v 54 := u7x0 (d2207 v h) (neg2 b19) (neg2 b12) (neg2 b29) (neg2 b30) (neg2 b91) b60
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b75 : ¬ v 75 := u3x0 (d1712 v h) (neg2 b30) (neg2 b29)
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b53 : ¬ v 53 := u4x2 h.g1.c373 (neg2 b18) (neg2 b19) (neg2 b54)
  have b79 : ¬ v 79 := u3x1 h.g8.c1436 (neg2 b91) b53
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b55 : v 55 := u4x2 h.g7.c1325 b53 b66 (neg2 b80)
  have b47 : v 47 := u8x0 (d2212 v h) (neg2 b18) (neg2 b19) (neg2 b12) (neg2 b29) (neg2 b30) (neg2 b91) b60
  have b46 : ¬ v 46 := u4x2 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b47)
  have b48 : ¬ v 48 := u4x1 h.g3.c586 (neg2 b47) (neg2 b54) (neg2 b55)
  exact u5x5 (d2163 v h) b46 (neg2 b91) b75 b48 b66

theorem d2214 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ ¬ v 12 ∨ ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b63 : ¬ v 63 := u3x0 (d2061 v h) (neg2 b30) (neg2 b29)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b35 : v 35 := u4x3 h.g5.c975 b31 b63 b34
  have b13 : ¬ v 13 := u3x0 (d1782 v h) (neg2 b30) (neg2 b35)
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b71 : ¬ v 71 := u4x3 h.g5.c974 b31 b63 b34
  have b6 : v 6 := u3x2 (d1857 v h) b14 b64
  have b5 : v 5 := u3x1 (d1839 v h) b13 b64
  have b11 : ¬ v 11 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b12)
  have b7 : v 7 := u3x0 (d1854 v h) b11 b13
  have b32 : ¬ v 32 := u3x1 (d1779 v h) (neg2 b7) (neg2 b30)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b69 : ¬ v 69 := u6x4 (d1709 v h) b64 (neg2 b91) b32 b63 (neg2 b29)
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d2215 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 91 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b63 : ¬ v 63 := u3x0 (d2061 v h) (neg2 b30) (neg2 b29)
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b65 : v 65 := u4x3 h.g5.c973 b31 b63 b34
  have b64 : v 64 := u5x0 (d2214 v h) (neg2 b12) (neg2 b29) (neg2 b30) (neg2 b91)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b19 : ¬ v 19 := u7x1 (d2213 v h) (neg2 b18) (neg2 b12) (neg2 b29) (neg2 b30) (neg2 b91) b60
  have b15 : v 15 := u4x0 h.g4.c773 b19 (neg2 b64) (neg2 b65)
  have b16 : v 16 := u4x0 h.g4.c800 b19 (neg2 b64) (neg2 b65)
  exact u4x4 h.g1.c295 (neg2 b15) (neg2 b16) (neg2 b29) (neg2 b30)

theorem d2216 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ v 19 ∨ ¬ v 64 ∨ ¬ v 30 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b15 : v 15 := u4x0 h.g4.c773 b19 (neg2 b64) (neg2 b65)
  have b16 : v 16 := u4x0 h.g4.c800 b19 (neg2 b64) (neg2 b65)
  exact u4x4 h.g1.c295 (neg2 b15) (neg2 b16) (neg2 b29) (neg2 b30)

theorem d2220 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 54 ∨ ¬ v 55 ∨ ¬ v 18 ∨ ¬ v 91 ∨ ¬ v 19 ∨ v 75 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b46 : ¬ v 46 := u4x2 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b47)
  have b48 : ¬ v 48 := u4x1 h.g3.c586 (neg2 b47) (neg2 b54) (neg2 b55)
  exact u5x5 (d2163 v h) b46 (neg2 b91) b75 b48 b66

theorem d2223 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 12 ∨ v 46 ∨ ¬ v 30 ∨ ¬ v 29 ∨ v 47 ∨ ¬ v 91 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : ¬ v 75 := u3x0 (d1712 v h) (neg2 b30) (neg2 b29)
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b48 : v 48 := u5x3 (d2163 v h) b46 (neg2 b91) b75 b66
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b59 : ¬ v 59 := u3x1 h.g8.c1431 (neg2 b91) b8
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b44 : v 44 := u4x0 h.g6.c1175 b47 b59 (neg2 b77)
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  have b34 : ¬ v 34 := u4x1 h.g2.c493 (neg2 b30) (neg2 b44) (neg2 b48)
  exact u4x4 h.g5.c975 b31 b63 b34 b35

theorem d2224 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 8 ∨ v 12 ∨ ¬ v 48 ∨ v 76 ∨ ¬ v 30 ∨ ¬ v 29 ∨ ¬ v 88 ∨ v 47 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b43 : ¬ v 43 := u4x2 h.g2.c484 (neg2 b29) (neg2 b30) (neg2 b44)
  have b34 : ¬ v 34 := u4x1 h.g2.c493 (neg2 b30) (neg2 b44) (neg2 b48)
  have b60 : v 60 := u4x1 (d2033 v h) b43 b76 b47
  have b35 : v 35 := u4x3 h.g5.c975 b31 b63 b34
  have b5 : ¬ v 5 := u7x5 (d2144 v h) (neg2 b35) b12 (neg2 b60) (neg2 b30) (neg2 b8) (neg2 b29)
  exact u3x3 h.g7.c1405 (neg2 b88) (neg2 b60) b5

theorem d2225 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 46 ∨ ¬ v 19 ∨ ¬ v 30 ∨ ¬ v 29 ∨ v 52 ∨ ¬ v 88 ∨ ¬ v 54 ∨ v 47 ∨ ¬ v 91 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : ¬ v 75 := u3x0 (d1712 v h) (neg2 b30) (neg2 b29)
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b48 : v 48 := u5x3 (d2163 v h) b46 (neg2 b91) b75 b66
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b53 : ¬ v 53 := u4x2 h.g1.c373 (neg2 b18) (neg2 b19) (neg2 b54)
  have b72 : ¬ v 72 := u3x0 (d2150 v h) (neg2 b30) (neg2 b29)
  have b79 : ¬ v 79 := u3x1 h.g7.c1411 (neg2 b88) b52
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b55 : v 55 := u5x2 (d1990 v h) b52 (neg2 b88) b63 b78
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b8 : v 8 := u8x0 (d2223 v h) b12 b46 (neg2 b30) (neg2 b29) b47 (neg2 b91) b63
  have b44 : ¬ v 44 := u10x0 (d2224 v h) (neg2 b8) b12 (neg2 b48) b76 (neg2 b30) (neg2 b29) (neg2 b88) b47 b63
  have b59 : v 59 := u4x2 h.g6.c1175 b44 b47 (neg2 b77)
  have b6 : v 6 := u3x2 h.g7.c1406 (neg2 b88) (neg2 b59)
  have b60 : ¬ v 60 := u5x0 (d1724 v h) (neg2 b8) (neg2 b88) (neg2 b6) (neg2 b91)
  have b43 : v 43 := u9x2 (d1984 v h) (neg2 b80) b90 b87 b52 (neg2 b6) b53 (neg2 b8) b47
  have b73 : ¬ v 73 := u5x0 (d1729 v h) (neg2 b8) (neg2 b88) (neg2 b6) (neg2 b91)
  have b34 : ¬ v 34 := u4x1 h.g2.c488 (neg2 b29) (neg2 b43) (neg2 b48)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b35 : v 35 := u4x3 h.g5.c975 b31 b63 b34
  have b41 : v 41 := u11x0 (d1730 v h) (neg2 b19) (neg2 b35) b73 b60 (neg2 b8) (neg2 b6) (neg2 b18) b63 (neg2 b30) (neg2 b29)
  have b36 : ¬ v 36 := u4x0 h.g3.c530 (neg2 b41) (neg2 b43) (neg2 b48)
  have b40 : ¬ v 40 := u4x0 h.g3.c565 (neg2 b41) (neg2 b54) (neg2 b55)
  exact u4x4 h.g5.c1040 b36 b40 b60 (neg2 b74)

theorem d2226 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 40 ∨ ¬ v 44 ∨ v 59 ∨ ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 48 ∨ v 72 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b39 : ¬ v 39 := u4x2 h.g1.c227 (neg2 b8) (neg2 b12) (neg2 b41)
  have b37 : ¬ v 37 := u4x0 h.g3.c535 (neg2 b41) (neg2 b44) (neg2 b48)
  have b73 : ¬ v 73 := u3x1 h.g8.c1434 (neg2 b91) b39
  have b74 : ¬ v 74 := u4x3 h.g5.c1067 b37 b40 b59
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d2227 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 88 ∨ ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b39 : v 39 := u3x2 h.g8.c1434 (neg2 b91) (neg2 b73)
  have b38 : v 38 := u3x2 h.g7.c1409 (neg2 b88) (neg2 b73)
  exact u4x4 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b38) (neg2 b39)

theorem d2228 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 74 ∨ ¬ v 44 ∨ v 59 ∨ ¬ v 8 ∨ ¬ v 7 ∨ ¬ v 12 ∨ ¬ v 48 ∨ v 72 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b41 : ¬ v 41 := u9x0 (d2226 v h) b40 (neg2 b44) b59 (neg2 b8) (neg2 b12) (neg2 b48) b72 (neg2 b91)
  have b37 : v 37 := u4x0 h.g5.c1073 b40 b41 (neg2 b74)
  have b39 : v 39 := u4x0 h.g6.c1127 b40 b41 (neg2 b74)
  exact u3x3 (d1785 v h) (neg2 b37) (neg2 b39) (neg2 b7)

theorem d2229 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 41 ∨ ¬ v 40 ∨ ¬ v 88 ∨ ¬ v 26 ∨ ¬ v 24 ∨ v 78 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b52 : ¬ v 52 := u4x2 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b54)
  have b55 : ¬ v 55 := u4x3 h.g3.c565 (neg2 b40) (neg2 b41) (neg2 b54)
  exact u5x5 (d1990 v h) b52 (neg2 b88) b55 b63 b78

theorem d2230 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 54 ∨ ¬ v 88 ∨ ¬ v 44 ∨ v 59 ∨ ¬ v 48 ∨ v 78 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b79 : ¬ v 79 := u3x1 h.g7.c1411 (neg2 b88) b52
  have b55 : v 55 := u5x2 (d1990 v h) b52 (neg2 b88) b63 b78
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b51 : ¬ v 51 := u4x2 h.g3.c577 (neg2 b44) (neg2 b48) (neg2 b55)
  exact u4x4 h.g6.c1283 b51 b54 b59 (neg2 b80)

theorem d2231 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 26 ∨ ¬ v 24 ∨ ¬ v 5 ∨ ¬ v 19 ∨ ¬ v 7 ∨ ¬ v 18 ∨ ¬ v 12 ∨ ¬ v 77 ∨ ¬ v 48 ∨ v 72 ∨ ¬ v 29 ∨ v 47 ∨ ¬ v 91 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b35 : v 35 := u4x3 h.g5.c975 b31 b63 b34
  have b14 : ¬ v 14 := u3x0 (d1818 v h) (neg2 b35) (neg2 b29)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  have b44 : v 44 := u4x0 h.g6.c1175 b47 b59 (neg2 b77)
  have b45 : ¬ v 45 := u3x2 (d1790 v h) (neg2 b44) (neg2 b5)
  have b89 : ¬ v 89 := u3x0 h.g7.c1418 (neg2 b77) b45
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b73 : ¬ v 73 := u5x0 (d2227 v h) (neg2 b88) (neg2 b5) (neg2 b7) (neg2 b91)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b40 : v 40 := u10x0 (d2228 v h) (neg2 b74) (neg2 b44) b59 (neg2 b8) (neg2 b7) (neg2 b12) (neg2 b48) b72 (neg2 b91)
  have b39 : ¬ v 39 := u4x2 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b40)
  have b41 : v 41 := u4x2 h.g6.c1109 b39 b66 (neg2 b74)
  have b54 : ¬ v 54 := u8x0 (d2229 v h) (neg2 b41) (neg2 b40) (neg2 b88) (neg2 b26) (neg2 b24) b78 b63
  have b52 : v 52 := u8x0 (d2230 v h) b54 (neg2 b88) (neg2 b44) b59 (neg2 b48) b78 b63
  have b51 : ¬ v 51 := u3x2 (d1796 v h) (neg2 b5) (neg2 b52)
  have b53 : ¬ v 53 := u4x3 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b52)
  have b80 : ¬ v 80 := u4x3 h.g6.c1283 b51 b54 b59
  have b79 : ¬ v 79 := u3x1 h.g8.c1436 (neg2 b91) b53
  exact u3x3 h.g8.c1448 b78 b79 b80

theorem d2232 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ v 78 ∨ ¬ v 52 ∨ v 54 ∨ ¬ v 88 ∨ v 59 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u3x2 h.g8.c1430 (neg2 b91) (neg2 b60)
  have b5 : v 5 := u3x2 h.g7.c1405 (neg2 b88) (neg2 b60)
  have b53 : ¬ v 53 := u4x3 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b52)
  have b51 : ¬ v 51 := u3x2 (d1796 v h) (neg2 b5) (neg2 b52)
  have b79 : ¬ v 79 := u3x1 h.g8.c1436 (neg2 b91) b53
  have b80 : ¬ v 80 := u4x3 h.g6.c1283 b51 b54 b59
  exact u3x3 h.g8.c1448 b78 b79 b80

theorem d2233 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 43 ∨ v 60 ∨ ¬ v 52 ∨ v 54 ∨ v 11 ∨ ¬ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b50 : ¬ v 50 := u4x2 h.g3.c568 (neg2 b43) (neg2 b44) (neg2 b51)
  have b5 : ¬ v 5 := u3x0 (d1796 v h) (neg2 b52) (neg2 b51)
  have b62 : v 62 := u4x3 h.g6.c1255 b50 b54 b60
  exact u3x3 (d1844 v h) (neg2 b62) b5 b11

theorem d2234 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 60 ∨ v 78 ∨ ¬ v 52 ∨ v 54 ∨ ¬ v 48 ∨ ¬ v 44 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b11 : ¬ v 11 := u3x1 (d1793 v h) (neg2 b44) (neg2 b48)
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b51 : ¬ v 51 := u7x0 (d2233 v h) (neg2 b43) b60 (neg2 b52) b54 b11 (neg2 b44)
  have b61 : v 61 := u4x3 h.g6.c1282 b51 b54 b59
  have b80 : ¬ v 80 := u4x3 h.g6.c1283 b51 b54 b59
  have b8 : v 8 := u3x2 (d1871 v h) (neg2 b61) b12
  have b6 : v 6 := u3x2 (d1862 v h) (neg2 b61) b12
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b50 : ¬ v 50 := u3x2 (d1832 v h) (neg2 b52) (neg2 b6)
  have b62 : ¬ v 62 := u4x0 (d1740 v h) b11 (neg2 b8) (neg2 b6)
  exact u4x4 h.g6.c1258 b50 b54 (neg2 b79) b62

theorem d2235 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 52 ∨ v 54 ∨ ¬ v 88 ∨ v 47 ∨ ¬ v 48 ∨ ¬ v 44 ∨ v 59 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b11 : ¬ v 11 := u3x1 (d1793 v h) (neg2 b44) (neg2 b48)
  have b60 : ¬ v 60 := u7x0 (d2232 v h) b78 (neg2 b52) b54 (neg2 b88) b59 (neg2 b91)
  have b43 : ¬ v 43 := u8x0 (d2234 v h) b60 b78 (neg2 b52) b54 (neg2 b48) (neg2 b44) b59
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  have b62 : v 62 := u4x3 h.g6.c1147 b43 b47 b60
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b45 : v 45 := u3x2 h.g7.c1410 (neg2 b88) (neg2 b76)
  have b5 : v 5 := u3x1 (d1844 v h) (neg2 b62) b11
  have b7 : v 7 := u3x1 (d1853 v h) (neg2 b62) b11
  exact u4x4 h.g0.c117 (neg2 b5) (neg2 b7) (neg2 b45) (neg2 b46)

theorem d2236 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ v 54 ∨ ¬ v 91 ∨ ¬ v 88 ∨ v 47 ∨ ¬ v 48 ∨ ¬ v 44 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : v 78 := u9x0 (d2235 v h) (neg2 b52) b54 (neg2 b88) b47 (neg2 b48) (neg2 b44) b59 (neg2 b91)
  have b50 : v 50 := u2x1 (d1878 v h) (neg2 b78)
  have b51 : v 51 := u2x1 (d1884 v h) (neg2 b78)
  have b43 : ¬ v 43 := u4x0 h.g3.c568 (neg2 b44) (neg2 b50) (neg2 b51)
  have b5 : ¬ v 5 := u3x0 (d1796 v h) (neg2 b52) (neg2 b51)
  have b45 : ¬ v 45 := u4x1 h.g3.c574 (neg2 b44) (neg2 b51) (neg2 b52)
  have b60 : ¬ v 60 := u3x1 h.g7.c1405 (neg2 b88) b5
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  exact u4x4 (d2033 v h) b43 b60 b76 b47

theorem d2237 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ v 63 ∨ ¬ v 56 ∨ ¬ v 51 ∨ ¬ v 48 ∨ ¬ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b11 : ¬ v 11 := u3x1 (d1793 v h) (neg2 b44) (neg2 b48)
  have b13 : ¬ v 13 := u3x0 (d1800 v h) (neg2 b51) (neg2 b56)
  have b5 : v 5 := u3x0 (d1845 v h) b11 b13
  have b34 : ¬ v 34 := u4x1 h.g2.c493 (neg2 b30) (neg2 b44) (neg2 b48)
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b35 : ¬ v 35 := u4x1 h.g2.c515 (neg2 b30) (neg2 b51) (neg2 b56)
  exact u4x4 h.g5.c975 b31 b63 b34 b35

theorem d2238 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 62 ∨ ¬ v 26 ∨ v 63 ∨ v 29 ∨ ¬ v 24 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b33 : v 33 := u4x1 h.g5.c937 b29 b34 b62
  have b31 : ¬ v 31 := u4x2 h.g1.c391 (neg2 b24) (neg2 b26) (neg2 b33)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b71 : ¬ v 71 := u4x3 h.g5.c974 b31 b63 b34
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d2242 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 5 ∨ ¬ v 61 ∨ ¬ v 44 ∨ ¬ v 62 ∨ ¬ v 50 ∨ ¬ v 88 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  have b60 : ¬ v 60 := u3x1 h.g7.c1405 (neg2 b88) b5
  have b8 : v 8 := u3x2 h.g8.c1439 (neg2 b92) (neg2 b61)
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b12 : ¬ v 12 := u4x3 h.g0.c17 (neg2 b7) (neg2 b11) (neg2 b8)
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b6 : v 6 := u3x2 (d1862 v h) (neg2 b61) b12
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  have b75 : v 75 := u9x7 (d1565 v h) (neg2 b6) (neg2 b11) b63 b5 (neg2 b7) (neg2 b8) b60 (neg2 b92)
  have b79 : ¬ v 79 := u3x1 h.g7.c1411 (neg2 b88) b52
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b78 : v 78 := u3x0 h.g8.c1448 b79 b80
  have b51 : ¬ v 51 := u4x3 h.g3.c568 (neg2 b43) (neg2 b44) (neg2 b50)
  exact u2x2 (d1884 v h) (neg2 b78) b51

theorem d2243 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 32 ∨ v 71 ∨ ¬ v 35 ∨ ¬ v 31 ∨ ¬ v 88 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b12 : ¬ v 12 := u4x1 h.g0.c203 (neg2 b6) (neg2 b31) (neg2 b34)
  have b14 : ¬ v 14 := u5x3 (d1622 v h) (neg2 b35) b71 (neg2 b6) (neg2 b88)
  have b8 : ¬ v 8 := u4x1 h.g0.c201 (neg2 b6) (neg2 b31) (neg2 b32)
  exact u3x3 (d1872 v h) b14 b12 b8

theorem d2244 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 55 ∨ v 63 ∨ v 66 ∨ v 79 ∨ ¬ v 32 ∨ ¬ v 31 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b52 : v 52 := u5x0 (d1990 v h) (neg2 b88) b55 b63 b78
  have b53 : v 53 := u4x0 h.g7.c1325 b66 b55 (neg2 b80)
  exact u4x4 h.g2.c516 (neg2 b31) (neg2 b32) (neg2 b52) (neg2 b53)

theorem d2247 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 65 ∨ ¬ v 44 ∨ ¬ v 43 ∨ ¬ v 64 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b15 : v 15 := u4x0 h.g4.c773 b19 (neg2 b64) (neg2 b65)
  have b16 : v 16 := u4x0 h.g4.c800 b19 (neg2 b64) (neg2 b65)
  exact u4x4 h.g1.c337 (neg2 b15) (neg2 b16) (neg2 b43) (neg2 b44)

theorem d2249 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 32 ∨ ¬ v 91 ∨ ¬ v 31 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x2 h.g8.c1430 (neg2 b91) (neg2 b60)
  have b5 : v 5 := u3x2 h.g7.c1405 (neg2 b88) (neg2 b60)
  exact u4x4 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31) (neg2 b32)

theorem d2250 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 70 ∨ v 54 ∨ v 53 ∨ ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b79 : ¬ v 79 := u3x1 h.g8.c1436 (neg2 b91) b53
  have b60 : ¬ v 60 := u5x0 (d2249 v h) (neg2 b32) (neg2 b91) (neg2 b31) (neg2 b88)
  have b50 : v 50 := u4x0 (d1672 v h) b54 b79 b60
  have b51 : ¬ v 51 := u4x3 h.g3.c568 (neg2 b43) (neg2 b44) (neg2 b50)
  have b78 : ¬ v 78 := u2x0 (d1884 v h) b51
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b59 : v 59 := u4x2 h.g6.c1283 b51 b54 (neg2 b80)
  have b8 : v 8 := u3x2 h.g8.c1431 (neg2 b91) (neg2 b59)
  have b6 : v 6 := u3x2 h.g7.c1406 (neg2 b88) (neg2 b59)
  exact u4x4 h.g0.c201 (neg2 b6) (neg2 b8) (neg2 b31) (neg2 b32)

theorem d2252 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 62 ∨ ¬ v 32 ∨ ¬ v 31 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x2 (d1850 v h) (neg2 b60) (neg2 b62)
  have b5 : v 5 := u3x2 h.g7.c1405 (neg2 b88) (neg2 b60)
  exact u4x4 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31) (neg2 b32)

theorem d2253 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 49 ∨ v 45 ∨ ¬ v 44 ∨ ¬ v 53 ∨ ¬ v 55 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b48 : ¬ v 48 := u4x1 h.g3.c577 (neg2 b44) (neg2 b51) (neg2 b55)
  have b46 : ¬ v 46 := u4x1 h.g3.c575 (neg2 b44) (neg2 b51) (neg2 b53)
  have b63 : v 63 := u4x1 h.g6.c1191 b45 b48 b49
  have b66 : v 66 := u4x1 h.g6.c1218 b46 b48 b49
  exact u2x2 (d1929 v h) (neg2 b63) (neg2 b66)

theorem d2254 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 60 ∨ ¬ v 32 ∨ ¬ v 31 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u3x2 h.g7.c1405 (neg2 b88) (neg2 b60)
  have b7 : ¬ v 7 := u4x1 h.g0.c75 (neg2 b5) (neg2 b31) (neg2 b32)
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b6 : v 6 := u3x2 h.g7.c1406 (neg2 b88) (neg2 b59)
  have b8 : ¬ v 8 := u4x1 h.g0.c201 (neg2 b6) (neg2 b31) (neg2 b32)
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  exact u3x3 (d1869 v h) (neg2 b59) b14 b8

theorem d2255 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 51 ∨ ¬ v 53 ∨ ¬ v 13 ∨ ¬ v 55 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b45 : ¬ v 45 := u3x2 (d1790 v h) (neg2 b44) (neg2 b5)
  have b49 : ¬ v 49 := u3x2 (d1794 v h) (neg2 b44) (neg2 b13)
  exact u6x6 (d2253 v h) (neg2 b51) b49 b45 (neg2 b44) (neg2 b53) (neg2 b55)

theorem d2256 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 44 ∨ v 59 ∨ ¬ v 92 ∨ ¬ v 33 ∨ v 30 ∨ ¬ v 32 ∨ ¬ v 31 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b47 : v 47 := u4x1 h.g6.c1174 b44 b59 b61
  have b46 : ¬ v 46 := u6x5 (d2173 v h) b59 (neg2 b32) b61 b30 b44
  have b45 : ¬ v 45 := u4x2 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b47)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d2257 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 79 ∨ ¬ v 32 ∨ ¬ v 70 ∨ v 54 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b29 : ¬ v 29 := u3x2 (d2075 v h) (neg2 b88) (neg2 b31)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b60 : v 60 := u4x3 (d1672 v h) b50 b54 b79
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b5 : v 5 := u3x2 h.g7.c1405 (neg2 b88) (neg2 b60)
  have b91 : ¬ v 91 := u5x2 (d2249 v h) (neg2 b60) (neg2 b32) (neg2 b31) (neg2 b88)
  have b62 : ¬ v 62 := u5x1 (d2252 v h) (neg2 b60) (neg2 b32) (neg2 b31) (neg2 b88)
  have b55 : v 55 := u4x2 h.g6.c1262 b50 b54 (neg2 b80)
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  have b7 : ¬ v 7 := u4x1 h.g0.c75 (neg2 b5) (neg2 b31) (neg2 b32)
  have b33 : v 33 := u4x1 h.g5.c934 b29 (neg2 b70) b62
  have b90 : ¬ v 90 := u2x0 (d1887 v h) b7
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b53 : v 53 := u3x2 h.g8.c1444 (neg2 b92) (neg2 b80)
  have b59 : ¬ v 59 := u5x0 (d2254 v h) (neg2 b60) (neg2 b32) (neg2 b31) (neg2 b88)
  have b51 : v 51 := u4x0 h.g6.c1283 b54 b59 (neg2 b80)
  have b44 : ¬ v 44 := u6x0 (d2255 v h) (neg2 b51) (neg2 b53) (neg2 b13) (neg2 b55) (neg2 b5)
  have b61 : v 61 := u9x0 (d2256 v h) b44 b59 (neg2 b92) (neg2 b33) b30 (neg2 b32) (neg2 b31) (neg2 b88)
  have b8 : v 8 := u3x2 h.g8.c1439 (neg2 b92) (neg2 b61)
  have b6 : ¬ v 6 := u4x0 h.g0.c201 (neg2 b8) (neg2 b31) (neg2 b32)
  have b12 : ¬ v 12 := u4x1 h.g1.c269 (neg2 b8) (neg2 b53) (neg2 b55)
  exact u3x3 (d1862 v h) (neg2 b61) b12 b6

theorem d2259 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 55 ∨ ¬ v 68 ∨ ¬ v 51 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b63 : ¬ v 63 := u2x0 (d1929 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b27 : ¬ v 27 := u4x1 h.g2.c451 (neg2 b23) (neg2 b51) (neg2 b55)
  exact u4x4 h.g4.c893 b24 b63 b27 (neg2 b68)

theorem d2263 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 50 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  exact u4x4 h.g1.c358 (neg2 b15) (neg2 b16) (neg2 b50) (neg2 b51)

theorem d2264 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 66 ∨ ¬ v 60 ∨ ¬ v 33 ∨ ¬ v 64 ∨ v 20 ∨ ¬ v 32 ∨ v 15 ∨ ¬ v 16 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b21 : ¬ v 21 := u3x1 (d1770 v h) (neg2 b13) (neg2 b16)
  have b19 : v 19 := u4x1 h.g4.c772 b15 (neg2 b64) b62
  have b18 : v 18 := u4x0 h.g4.c813 b66 b20 b21
  exact u4x4 h.g1.c310 (neg2 b18) (neg2 b19) (neg2 b32) (neg2 b33)

theorem d2265 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 92 ∨ v 53 ∨ v 44 ∨ v 59 ∨ ¬ v 88 ∨ ¬ v 55 ∨ ¬ v 32 ∨ ¬ v 78 ∨ v 15 ∨ ¬ v 16 ∨ v 63 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b20 : ¬ v 20 := u4x1 h.g1.c367 (neg2 b16) (neg2 b51) (neg2 b55)
  have b5 : v 5 := u3x2 h.g7.c1405 (neg2 b88) (neg2 b60)
  have b66 : ¬ v 66 := u5x0 (d2259 v h) (neg2 b55) (neg2 b68) (neg2 b51) (neg2 b5)
  have b7 : v 7 := u9x0 (d2264 v h) b66 (neg2 b60) (neg2 b33) (neg2 b64) b20 (neg2 b32) b15 (neg2 b16)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b21 : v 21 := u4x3 h.g4.c810 b18 b66 (neg2 b64)
  have b65 : ¬ v 65 := u4x3 h.g4.c809 b18 b66 (neg2 b64)
  have b56 : ¬ v 56 := u4x3 h.g1.c368 (neg2 b16) (neg2 b21) (neg2 b51)
  have b8 : ¬ v 8 := u5x2 (d1512 v h) (neg2 b5) b65 (neg2 b7) (neg2 b78)
  have b67 : v 67 := u4x2 h.g7.c1320 b53 b66 b56
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b47 : v 47 := u4x1 h.g6.c1174 b44 b59 b61
  have b48 : ¬ v 48 := u4x3 h.g2.c502 (neg2 b33) (neg2 b34) (neg2 b47)
  have b45 : ¬ v 45 := u6x4 (d2129 v h) (neg2 b5) (neg2 b24) b48 (neg2 b67) b61
  exact u4x4 h.g6.c1189 b45 b63 b48 b65

theorem d2266 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 60 ∨ ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 92 ∨ v 90 ∨ v 53 ∨ v 44 ∨ v 59 ∨ ¬ v 88 ∨ v 11 ∨ ¬ v 55 ∨ ¬ v 50 ∨ ¬ v 16 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b12 : ¬ v 12 := u3x1 (d1835 v h) (neg2 b55) (neg2 b50)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b65 : ¬ v 65 := u4x3 (d1911 v h) b18 b90 (neg2 b64)
  have b6 : v 6 := u3x2 (d1861 v h) b12 b65
  have b5 : v 5 := u3x0 (d1843 v h) b11 b65
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b66 : ¬ v 66 := u5x0 (d1739 v h) (neg2 b68) (neg2 b55) (neg2 b6) (neg2 b50)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b47 : v 47 := u4x1 h.g6.c1174 b44 b59 b61
  have b56 : ¬ v 56 := u3x0 (d1836 v h) (neg2 b14) (neg2 b50)
  have b48 : ¬ v 48 := u4x3 h.g2.c502 (neg2 b33) (neg2 b34) (neg2 b47)
  have b67 : v 67 := u4x2 h.g7.c1320 b53 b66 b56
  have b45 : v 45 := u4x0 h.g6.c1189 b63 b48 b65
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  exact u6x6 (d1551 v h) (neg2 b24) (neg2 b47) (neg2 b45) (neg2 b6) b60 (neg2 b68)

theorem d2267 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 92 ∨ v 53 ∨ v 44 ∨ v 59 ∨ ¬ v 88 ∨ v 35 ∨ ¬ v 55 ∨ ¬ v 32 ∨ ¬ v 78 ∨ ¬ v 50 ∨ ¬ v 16 ∨ v 63 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b90 : ¬ v 90 := u3x0 h.g8.c1428 (neg2 b78) b53
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b12 : ¬ v 12 := u3x1 (d1835 v h) (neg2 b55) (neg2 b50)
  have b20 : ¬ v 20 := u4x1 h.g1.c367 (neg2 b16) (neg2 b51) (neg2 b55)
  have b11 : ¬ v 11 := u3x1 (d1799 v h) (neg2 b51) (neg2 b55)
  have b15 : ¬ v 15 := u4x0 h.g1.c358 (neg2 b16) (neg2 b50) (neg2 b51)
  have b30 : ¬ v 30 := u4x0 h.g2.c514 (neg2 b34) (neg2 b51) (neg2 b55)
  have b33 : v 33 := u4x1 h.g5.c960 b30 b59 b35
  have b60 : ¬ v 60 := u15x0 (d2265 v h) (neg2 b33) (neg2 b34) (neg2 b92) b53 b44 b59 (neg2 b88) (neg2 b55) (neg2 b32) (neg2 b78) b15 (neg2 b16) b63 (neg2 b51)
  have b7 : ¬ v 7 := u15x0 (d2266 v h) b60 (neg2 b33) (neg2 b34) (neg2 b92) b90 b53 b44 b59 (neg2 b88) b11 (neg2 b55) (neg2 b50) (neg2 b16) b63
  have b62 : ¬ v 62 := u3x0 (d1853 v h) b7 b11
  have b13 : v 13 := u3x2 (d1854 v h) b7 b11
  have b19 : v 19 := u4x1 h.g4.c769 b15 b60 b62
  have b21 : ¬ v 21 := u3x1 (d1770 v h) (neg2 b13) (neg2 b16)
  have b18 : ¬ v 18 := u4x0 h.g1.c310 (neg2 b19) (neg2 b32) (neg2 b33)
  have b66 : v 66 := u4x1 h.g4.c813 b18 b20 b21
  have b65 : ¬ v 65 := u4x3 (d1911 v h) b18 b90 (neg2 b64)
  have b6 : ¬ v 6 := u5x3 (d1739 v h) (neg2 b66) (neg2 b68) (neg2 b55) (neg2 b50)
  exact u3x3 (d1861 v h) b12 b65 b6

theorem d2268 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 60 ∨ ¬ v 33 ∨ ¬ v 64 ∨ v 20 ∨ v 11 ∨ ¬ v 55 ∨ ¬ v 32 ∨ v 15 ∨ ¬ v 50 ∨ ¬ v 16 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b12 : ¬ v 12 := u3x1 (d1835 v h) (neg2 b55) (neg2 b50)
  have b90 : ¬ v 90 := u2x0 (d1887 v h) b7
  have b62 : ¬ v 62 := u3x0 (d1853 v h) b7 b11
  have b13 : v 13 := u3x2 (d1854 v h) b7 b11
  have b68 : v 68 := u3x0 (d1852 v h) b11 b7
  have b19 : v 19 := u4x1 h.g4.c769 b15 b60 b62
  have b21 : ¬ v 21 := u3x1 (d1770 v h) (neg2 b13) (neg2 b16)
  have b18 : ¬ v 18 := u4x0 h.g1.c310 (neg2 b19) (neg2 b32) (neg2 b33)
  have b66 : v 66 := u4x1 h.g4.c813 b18 b20 b21
  have b65 : ¬ v 65 := u4x3 (d1911 v h) b18 b90 (neg2 b64)
  have b6 : ¬ v 6 := u5x3 (d1739 v h) (neg2 b66) (neg2 b68) (neg2 b55) (neg2 b50)
  exact u3x3 (d1861 v h) b12 b65 b6

theorem d2269 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 50 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  exact u4x4 h.g2.c442 (neg2 b22) (neg2 b23) (neg2 b50) (neg2 b51)

theorem d2270 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 33 ∨ v 59 ∨ ¬ v 88 ∨ v 35 ∨ ¬ v 55 ∨ ¬ v 32 ∨ ¬ v 50 ∨ ¬ v 16 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b20 : ¬ v 20 := u4x1 h.g1.c367 (neg2 b16) (neg2 b51) (neg2 b55)
  have b11 : ¬ v 11 := u3x1 (d1799 v h) (neg2 b51) (neg2 b55)
  have b66 : ¬ v 66 := u3x0 (d2269 v h) (neg2 b50) (neg2 b51)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b15 : ¬ v 15 := u4x0 h.g1.c358 (neg2 b16) (neg2 b50) (neg2 b51)
  have b63 : ¬ v 63 := u3x0 (d2263 v h) (neg2 b50) (neg2 b51)
  have b7 : v 7 := u11x0 (d2268 v h) b60 (neg2 b33) (neg2 b64) b20 b11 (neg2 b55) (neg2 b32) b15 (neg2 b50) (neg2 b16)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b53 : ¬ v 53 := u3x2 (d1797 v h) (neg2 b51) (neg2 b7)
  have b91 : ¬ v 91 := u3x0 h.g8.c1432 (neg2 b64) b18
  have b65 : ¬ v 65 := u4x3 h.g4.c809 b18 b66 (neg2 b64)
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b5 : v 5 := u3x0 (d1843 v h) b11 b65
  have b44 : ¬ v 44 := u6x0 (d1523 v h) b63 (neg2 b55) b65 (neg2 b5) (neg2 b51)
  have b34 : ¬ v 34 := u15x3 (d2266 v h) (neg2 b7) b60 (neg2 b33) (neg2 b92) b90 b53 b44 b59 (neg2 b88) b11 (neg2 b55) (neg2 b50) (neg2 b16) b63
  have b31 : ¬ v 31 := u4x2 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b32)
  exact u4x4 h.g5.c975 b31 b63 b34 b35

theorem d2271 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 59 ∨ ¬ v 88 ∨ v 35 ∨ ¬ v 55 ∨ ¬ v 32 ∨ ¬ v 50 ∨ ¬ v 16 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b20 : ¬ v 20 := u4x1 h.g1.c367 (neg2 b16) (neg2 b51) (neg2 b55)
  have b66 : ¬ v 66 := u3x0 (d2269 v h) (neg2 b50) (neg2 b51)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b15 : ¬ v 15 := u4x0 h.g1.c358 (neg2 b16) (neg2 b50) (neg2 b51)
  have b63 : ¬ v 63 := u3x0 (d2263 v h) (neg2 b50) (neg2 b51)
  have b60 : v 60 := u10x0 (d2270 v h) (neg2 b33) b59 (neg2 b88) b35 (neg2 b55) (neg2 b32) (neg2 b50) (neg2 b16) (neg2 b51)
  have b7 : v 7 := u9x0 (d2264 v h) b66 (neg2 b60) (neg2 b33) (neg2 b64) b20 (neg2 b32) b15 (neg2 b16)
  have b5 : v 5 := u3x2 h.g7.c1405 (neg2 b88) (neg2 b60)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b53 : ¬ v 53 := u3x2 (d1797 v h) (neg2 b51) (neg2 b7)
  have b52 : ¬ v 52 := u3x1 (d1796 v h) (neg2 b5) (neg2 b51)
  have b31 : ¬ v 31 := u4x2 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b32)
  have b91 : ¬ v 91 := u3x0 h.g8.c1432 (neg2 b64) b18
  have b65 : ¬ v 65 := u4x3 h.g4.c809 b18 b66 (neg2 b64)
  have b79 : ¬ v 79 := u3x1 h.g7.c1411 (neg2 b88) b52
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b44 : ¬ v 44 := u6x0 (d1523 v h) b63 (neg2 b55) b65 (neg2 b5) (neg2 b51)
  have b78 : ¬ v 78 := u14x9 (d2267 v h) (neg2 b34) (neg2 b92) b53 b44 b59 (neg2 b88) b35 (neg2 b55) (neg2 b32) (neg2 b50) (neg2 b16) b63 (neg2 b51)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  exact u3x3 h.g8.c1448 b78 b79 b80

theorem d2272 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 88 ∨ v 35 ∨ ¬ v 55 ∨ ¬ v 32 ∨ ¬ v 50 ∨ ¬ v 16 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b29 : ¬ v 29 := u2x1 (d1989 v h) (neg2 b50)
  have b33 : ¬ v 33 := u9x0 (d2271 v h) b59 (neg2 b88) b35 (neg2 b55) (neg2 b32) (neg2 b50) (neg2 b16) (neg2 b51)
  have b34 : v 34 := u4x2 h.g5.c939 b29 b33 b35
  have b30 : v 30 := u4x0 h.g5.c960 b33 b59 b35
  exact u4x4 h.g2.c514 (neg2 b30) (neg2 b34) (neg2 b51) (neg2 b55)

theorem d2273 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 79 ∨ ¬ v 5 ∨ v 53 ∨ ¬ v 34 ∨ ¬ v 59 ∨ ¬ v 88 ∨ ¬ v 32 ∨ v 66 ∨ v 63 ∨ ¬ v 16 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : v 6 := u3x2 h.g7.c1406 (neg2 b88) (neg2 b59)
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b91 : ¬ v 91 := u3x0 h.g8.c1432 (neg2 b64) b18
  have b65 : ¬ v 65 := u4x3 h.g4.c809 b18 b66 (neg2 b64)
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b73 : ¬ v 73 := u7x0 (d1619 v h) (neg2 b6) (neg2 b14) (neg2 b7) (neg2 b5) (neg2 b88) b66
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b78 : v 78 := u3x0 h.g8.c1448 b79 b80
  have b72 : ¬ v 72 := u2x1 (d1616 v h) (neg2 b78)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b39 : v 39 := u3x2 h.g8.c1442 (neg2 b92) (neg2 b74)
  have b41 : ¬ v 41 := u4x3 h.g2.c479 (neg2 b32) (neg2 b34) (neg2 b39)
  have b38 : ¬ v 38 := u4x2 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b39)
  exact u4x4 h.g5.c1081 b38 b63 b41 b65

theorem d2274 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 65 ∨ ¬ v 8 ∨ ¬ v 13 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 66 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b42 : v 42 := u6x0 (d1725 v h) b41 (neg2 b8) (neg2 b6) b63 b66
  have b38 : v 38 := u4x0 h.g5.c1081 b63 b41 b65
  exact u4x4 h.g0.c99 (neg2 b5) (neg2 b13) (neg2 b38) (neg2 b42)

theorem d2275 (v : Nat → Prop) (h : Inputs v) : v 65 ∨ v 72 ∨ ¬ v 8 ∨ ¬ v 92 ∨ ¬ v 13 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 34 ∨ ¬ v 32 ∨ v 66 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : ¬ v 65 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b41 : v 41 := u8x0 (d2274 v h) b65 (neg2 b8) (neg2 b13) (neg2 b5) (neg2 b6) b66 b63
  have b39 : ¬ v 39 := u4x2 h.g2.c479 (neg2 b32) (neg2 b34) (neg2 b41)
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b38 : v 38 := u4x0 h.g5.c1078 b63 (neg2 b73) b65
  have b42 : v 42 := u4x3 h.g6.c1107 b39 b66 (neg2 b73)
  exact u4x4 h.g0.c99 (neg2 b5) (neg2 b13) (neg2 b38) (neg2 b42)

theorem d2276 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 72 ∨ ¬ v 8 ∨ ¬ v 92 ∨ ¬ v 13 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b42 : ¬ v 42 := u4x3 h.g0.c99 (neg2 b5) (neg2 b13) (neg2 b38)
  have b39 : ¬ v 39 := u4x3 h.g0.c222 (neg2 b6) (neg2 b8) (neg2 b38)
  have b73 : ¬ v 73 := u4x2 h.g6.c1107 b39 b66 b42
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d2277 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 92 ∨ ¬ v 13 ∨ ¬ v 5 ∨ ¬ v 88 ∨ v 69 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b35 : v 35 := u4x3 h.g5.c999 b32 b66 (neg2 b70)
  exact u4x4 h.g0.c78 (neg2 b5) (neg2 b13) (neg2 b31) (neg2 b35)

theorem d2278 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 60 ∨ ¬ v 59 ∨ ¬ v 88 ∨ ¬ v 50 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u3x2 h.g7.c1405 (neg2 b88) (neg2 b60)
  have b6 : v 6 := u3x2 h.g7.c1406 (neg2 b88) (neg2 b59)
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  have b79 : ¬ v 79 := u3x1 h.g7.c1411 (neg2 b88) b52
  have b66 : ¬ v 66 := u3x0 (d2269 v h) (neg2 b50) (neg2 b51)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b29 : ¬ v 29 := u2x1 (d1989 v h) (neg2 b50)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b63 : ¬ v 63 := u3x0 (d2263 v h) (neg2 b50) (neg2 b51)
  have b91 : ¬ v 91 := u3x0 h.g8.c1430 (neg2 b60) b7
  have b13 : v 13 := u3x0 (d1851 v h) b7 (neg2 b60)
  have b62 : ¬ v 62 := u3x1 (d1850 v h) (neg2 b60) b7
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b56 : ¬ v 56 := u3x2 (d1800 v h) (neg2 b13) (neg2 b51)
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b8 : v 8 := u3x2 (d1869 v h) (neg2 b59) b14
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b67 : v 67 := u4x2 h.g7.c1320 b53 b66 b56
  have b78 : v 78 := u3x0 h.g8.c1448 b79 b80
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b72 : ¬ v 72 := u2x1 (d1616 v h) (neg2 b78)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b28 : ¬ v 28 := u4x3 h.g0.c57 (neg2 b5) (neg2 b13) (neg2 b24)
  have b26 : v 26 := u4x1 h.g4.c882 b23 (neg2 b67) b28
  have b34 : v 34 := u7x0 (d2238 v h) b62 (neg2 b26) b63 b29 (neg2 b24) (neg2 b88)
  have b38 : ¬ v 38 := u8x0 (d2276 v h) b72 (neg2 b8) (neg2 b92) (neg2 b13) (neg2 b5) (neg2 b6) b66
  have b73 : ¬ v 73 := u3x1 h.g7.c1409 (neg2 b88) b38
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b39 : v 39 := u3x2 h.g8.c1442 (neg2 b92) (neg2 b74)
  have b32 : v 32 := u7x0 (d2277 v h) (neg2 b92) (neg2 b13) (neg2 b5) (neg2 b88) b69 b66
  have b41 : v 41 := u4x2 h.g5.c1082 b38 b63 (neg2 b74)
  exact u4x4 h.g2.c479 (neg2 b32) (neg2 b34) (neg2 b39) (neg2 b41)

theorem d2279 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 59 ∨ ¬ v 88 ∨ ¬ v 50 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u3x2 h.g7.c1406 (neg2 b88) (neg2 b59)
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  have b79 : ¬ v 79 := u3x1 h.g7.c1411 (neg2 b88) b52
  have b66 : ¬ v 66 := u3x0 (d2269 v h) (neg2 b50) (neg2 b51)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b29 : ¬ v 29 := u2x1 (d1989 v h) (neg2 b50)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b63 : ¬ v 63 := u3x0 (d2263 v h) (neg2 b50) (neg2 b51)
  have b5 : v 5 := u3x2 h.g7.c1405 (neg2 b88) (neg2 b60)
  have b7 : v 7 := u6x0 (d2278 v h) (neg2 b60) (neg2 b59) (neg2 b88) (neg2 b50) (neg2 b51)
  have b53 : ¬ v 53 := u3x2 (d1797 v h) (neg2 b51) (neg2 b7)
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b91 : ¬ v 91 := u3x0 h.g8.c1431 (neg2 b59) b8
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b61 : ¬ v 61 := u4x3 h.g4.c728 b8 b66 (neg2 b59)
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b56 : ¬ v 56 := u3x0 (d1836 v h) (neg2 b14) (neg2 b50)
  have b73 : ¬ v 73 := u7x0 (d1619 v h) (neg2 b6) (neg2 b14) (neg2 b7) (neg2 b5) (neg2 b88) b66
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b67 : v 67 := u4x2 h.g7.c1320 b53 b66 b56
  have b78 : v 78 := u3x0 h.g8.c1448 b79 b80
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b72 : ¬ v 72 := u2x1 (d1616 v h) (neg2 b78)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b28 : ¬ v 28 := u4x3 h.g0.c183 (neg2 b6) (neg2 b14) (neg2 b24)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b26 : v 26 := u4x1 h.g4.c882 b23 (neg2 b67) b28
  have b39 : v 39 := u3x2 h.g8.c1442 (neg2 b92) (neg2 b74)
  have b70 : ¬ v 70 := u6x0 (d1625 v h) (neg2 b5) (neg2 b88) (neg2 b26) (neg2 b24) b61
  have b38 : ¬ v 38 := u4x2 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b39)
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b41 : v 41 := u4x2 h.g5.c1082 b38 b63 (neg2 b74)
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b31 : ¬ v 31 := u5x3 (d2254 v h) (neg2 b59) (neg2 b60) (neg2 b32) (neg2 b88)
  have b34 : ¬ v 34 := u4x1 h.g2.c479 (neg2 b32) (neg2 b39) (neg2 b41)
  exact u4x4 h.g5.c974 b31 b63 b34 (neg2 b71)

theorem d2280 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 41 ∨ ¬ v 39 ∨ ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 88 ∨ v 69 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b34 : ¬ v 34 := u4x1 h.g2.c479 (neg2 b32) (neg2 b39) (neg2 b41)
  have b31 : ¬ v 31 := u4x2 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b32)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b71 : ¬ v 71 := u4x3 h.g5.c974 b31 b63 b34
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d2281 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 35 ∨ ¬ v 31 ∨ ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u3x2 h.g7.c1406 (neg2 b88) (neg2 b59)
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b14 : ¬ v 14 := u4x1 h.g0.c204 (neg2 b6) (neg2 b31) (neg2 b35)
  exact u3x3 (d1869 v h) (neg2 b59) b14 b8

theorem d2282 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 35 ∨ ¬ v 31 ∨ ¬ v 92 ∨ ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b59 : ¬ v 59 := u6x0 (d2281 v h) (neg2 b35) (neg2 b31) (neg2 b5) (neg2 b7) (neg2 b88)
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b14 : ¬ v 14 := u4x1 h.g0.c204 (neg2 b6) (neg2 b31) (neg2 b35)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b67 : v 67 := u3x0 (d1866 v h) b14 b8
  have b33 : v 33 := u4x1 h.g5.c958 b30 b59 b61
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  exact u6x6 (d2088 v h) (neg2 b24) (neg2 b5) b59 (neg2 b33) b61 (neg2 b31)

theorem d2283 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 14 ∨ v 67 ∨ ¬ v 92 ∨ v 66 ∨ ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b53 : ¬ v 53 := u3x2 (d1797 v h) (neg2 b51) (neg2 b7)
  have b52 : ¬ v 52 := u3x1 (d1796 v h) (neg2 b5) (neg2 b51)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b56 : v 56 := u4x3 h.g7.c1320 b53 b66 b67
  have b79 : ¬ v 79 := u3x1 h.g7.c1411 (neg2 b88) b52
  have b78 : v 78 := u3x0 h.g8.c1448 b79 b80
  have b50 : ¬ v 50 := u3x2 (d1836 v h) (neg2 b56) (neg2 b14)
  exact u2x2 (d1878 v h) (neg2 b78) b50

theorem d2284 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 92 ∨ ¬ v 35 ∨ v 66 ∨ ¬ v 31 ∨ ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b59 : ¬ v 59 := u6x0 (d2281 v h) (neg2 b35) (neg2 b31) (neg2 b5) (neg2 b7) (neg2 b88)
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b33 : v 33 := u4x1 h.g5.c958 b30 b59 b61
  have b24 : ¬ v 24 := u6x0 (d2088 v h) (neg2 b5) b59 (neg2 b33) b61 (neg2 b31)
  have b67 : ¬ v 67 := u3x1 h.g7.c1407 (neg2 b88) b24
  have b14 : v 14 := u3x1 (d1866 v h) b67 b8
  have b51 : ¬ v 51 := u8x0 (d2283 v h) (neg2 b14) b67 (neg2 b92) b66 (neg2 b5) (neg2 b7) (neg2 b88)
  have b54 : v 54 := u4x1 h.g6.c1282 b51 b59 b61
  have b56 : ¬ v 56 := u4x3 h.g3.c524 (neg2 b33) (neg2 b35) (neg2 b54)
  have b53 : v 53 := u4x0 h.g7.c1320 b66 b67 b56
  have b46 : ¬ v 46 := u6x0 (d1473 v h) b59 b61 (neg2 b54) (neg2 b7) (neg2 b53)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b49 : v 49 := u4x3 h.g6.c1212 b46 b66 b67
  have b45 : ¬ v 45 := u4x2 h.g2.c498 (neg2 b31) (neg2 b35) (neg2 b49)
  have b43 : ¬ v 43 := u3x0 (d1830 v h) (neg2 b49) (neg2 b14)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d2285 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 14 ∨ ¬ v 8 ∨ ¬ v 64 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b21 : ¬ v 21 := u3x0 (d1806 v h) (neg2 b14) (neg2 b15)
  exact u4x4 h.g4.c819 b18 (neg2 b63) (neg2 b64) b21

theorem d2286 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 78 ∨ ¬ v 92 ∨ v 63 ∨ v 6 ∨ ¬ v 8 ∨ ¬ v 7 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b79 : ¬ v 79 := u3x1 h.g7.c1411 (neg2 b88) b52
  have b55 : v 55 := u5x2 (d1990 v h) b52 (neg2 b88) b63 b78
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b53 : v 53 := u3x2 h.g8.c1444 (neg2 b92) (neg2 b80)
  have b51 : ¬ v 51 := u3x0 (d1797 v h) (neg2 b7) (neg2 b53)
  have b12 : ¬ v 12 := u4x1 h.g1.c269 (neg2 b8) (neg2 b53) (neg2 b55)
  have b54 : v 54 := u4x1 h.g6.c1283 b51 b59 (neg2 b80)
  exact u8x8 (d1465 v h) b12 b6 b59 (neg2 b8) (neg2 b54) (neg2 b7) (neg2 b53) (neg2 b92)

theorem d2287 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 31 ∨ ¬ v 92 ∨ v 63 ∨ ¬ v 8 ∨ v 66 ∨ ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b32 : ¬ v 32 := u4x3 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31)
  have b29 : ¬ v 29 := u3x2 (d2075 v h) (neg2 b88) (neg2 b31)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b35 : v 35 := u4x3 h.g5.c999 b32 b66 (neg2 b70)
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b52 : v 52 := u8x0 (d2286 v h) b78 (neg2 b92) b63 b6 (neg2 b8) (neg2 b7) (neg2 b88)
  have b56 : ¬ v 56 := u4x3 h.g2.c519 (neg2 b31) (neg2 b35) (neg2 b52)
  have b53 : ¬ v 53 := u4x3 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b52)
  have b79 : ¬ v 79 := u4x2 h.g7.c1323 b53 b66 b56
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  exact u3x3 h.g8.c1448 b78 b79 b80

theorem d2288 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 92 ∨ ¬ v 14 ∨ ¬ v 8 ∨ v 66 ∨ ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b63 : ¬ v 63 := u4x0 (d2285 v h) (neg2 b14) (neg2 b8) (neg2 b64)
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  have b78 : v 78 := u9x0 (d2287 v h) (neg2 b31) (neg2 b92) b63 (neg2 b8) b66 (neg2 b5) (neg2 b7) (neg2 b88)
  have b50 : v 50 := u2x1 (d1878 v h) (neg2 b78)
  have b51 : v 51 := u2x1 (d1884 v h) (neg2 b78)
  have b56 : ¬ v 56 := u3x0 (d1836 v h) (neg2 b14) (neg2 b50)
  have b52 : ¬ v 52 := u3x1 (d1796 v h) (neg2 b5) (neg2 b51)
  have b67 : v 67 := u8x2 (d2283 v h) (neg2 b51) (neg2 b14) (neg2 b92) b66 (neg2 b5) (neg2 b7) (neg2 b88)
  have b55 : v 55 := u4x2 h.g7.c1308 b52 (neg2 b78) b56
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b12 : ¬ v 12 := u3x1 (d1835 v h) (neg2 b55) (neg2 b50)
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  have b33 : v 33 := u4x1 h.g5.c958 b30 b59 b61
  exact u6x6 (d2088 v h) (neg2 b24) (neg2 b5) b59 (neg2 b33) b61 (neg2 b31)

theorem d2289 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 92 ∨ ¬ v 14 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b50 : v 50 := u2x1 (d1878 v h) (neg2 b78)
  have b51 : v 51 := u2x1 (d1884 v h) (neg2 b78)
  have b65 : v 65 := u5x1 (d1512 v h) (neg2 b5) (neg2 b8) (neg2 b7) (neg2 b78)
  have b29 : ¬ v 29 := u2x1 (d1989 v h) (neg2 b50)
  have b66 : ¬ v 66 := u3x0 (d2269 v h) (neg2 b50) (neg2 b51)
  have b18 : v 18 := u4x0 h.g4.c809 b66 (neg2 b64) (neg2 b65)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b31 : ¬ v 31 := u8x0 (d2288 v h) (neg2 b92) (neg2 b14) (neg2 b8) b66 (neg2 b5) (neg2 b7) (neg2 b88)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b19 : v 19 := u4x1 h.g4.c773 b15 (neg2 b64) (neg2 b65)
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b32 : v 32 := u3x2 h.g8.c1441 (neg2 b92) (neg2 b71)
  have b30 : ¬ v 30 := u3x2 (d1779 v h) (neg2 b7) (neg2 b32)
  have b33 : ¬ v 33 := u4x3 h.g1.c310 (neg2 b18) (neg2 b19) (neg2 b32)
  exact u4x4 h.g5.c959 b30 b33 b59 (neg2 b71)

theorem d2290 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 33 ∨ v 70 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b71 : ¬ v 71 := u4x3 h.g5.c959 b30 b33 b59
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d2292 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 26 ∨ v 61 ∨ ¬ v 24 ∨ ¬ v 5 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b51 : ¬ v 51 := u3x2 (d1796 v h) (neg2 b5) (neg2 b52)
  have b54 : ¬ v 54 := u4x3 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b52)
  exact u4x4 h.g6.c1282 b51 b54 b59 b61

theorem d2294 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 26 ∨ ¬ v 24 ∨ v 47 ∨ ¬ v 91 ∨ ¬ v 8 ∨ ¬ v 19 ∨ ¬ v 18 ∨ ¬ v 12 ∨ ¬ v 5 ∨ ¬ v 7 ∨ v 63 ∨ v 72 ∨ v 75 ∨ ¬ v 29 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b45 : ¬ v 45 := u3x2 (d1790 v h) (neg2 b44) (neg2 b5)
  have b46 : ¬ v 46 := u3x2 (d1791 v h) (neg2 b44) (neg2 b7)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b48 : v 48 := u5x3 (d2163 v h) b46 (neg2 b91) b75 b66
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  exact u15x15 (d2231 v h) (neg2 b8) (neg2 b26) (neg2 b24) (neg2 b5) (neg2 b19) (neg2 b7) (neg2 b18) (neg2 b12) (neg2 b77) (neg2 b48) b72 (neg2 b29) b47 (neg2 b91) b63

theorem d2295 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 51 ∨ ¬ v 8 ∨ ¬ v 19 ∨ ¬ v 18 ∨ ¬ v 68 ∨ ¬ v 12 ∨ ¬ v 5 ∨ ¬ v 7 ∨ v 6 ∨ v 63 ∨ v 72 ∨ v 75 ∨ v 78 ∨ v 87 ∨ ¬ v 29 ∨ v 59 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b66 : ¬ v 66 := u2x0 (d2026 v h) (neg2 b29)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b79 : ¬ v 79 := u3x1 h.g7.c1411 (neg2 b88) b52
  have b55 : v 55 := u5x2 (d1990 v h) b52 (neg2 b88) b63 b78
  have b92 : ¬ v 92 := u8x2 (d2286 v h) b52 b78 b63 b6 (neg2 b8) (neg2 b7) (neg2 b88)
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b53 : ¬ v 53 := u4x2 h.g1.c269 (neg2 b8) (neg2 b12) (neg2 b55)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b54 : v 54 := u4x1 h.g6.c1283 b51 b59 (neg2 b80)
  have b67 : v 67 := u4x2 h.g7.c1319 b53 b66 (neg2 b80)
  have b47 : ¬ v 47 := u8x0 (d2220 v h) (neg2 b54) (neg2 b55) (neg2 b18) (neg2 b91) (neg2 b19) b75 b66
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b26 : v 26 := u4x1 h.g4.c881 b23 (neg2 b67) (neg2 b68)
  have b44 : ¬ v 44 := u16x0 (d2294 v h) (neg2 b26) (neg2 b24) b47 (neg2 b91) (neg2 b8) (neg2 b19) (neg2 b18) (neg2 b12) (neg2 b5) (neg2 b7) b63 b72 b75 (neg2 b29) (neg2 b88)
  have b77 : ¬ v 77 := u4x3 h.g6.c1175 b44 b47 b59
  have b45 : v 45 := u6x1 (d1517 v h) b59 b6 b47 b87 b44
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b46 : ¬ v 46 := u4x3 h.g0.c117 (neg2 b5) (neg2 b7) (neg2 b45)
  exact u3x3 h.g8.c1435 (neg2 b91) (neg2 b76) b46

theorem d2296 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 47 ∨ ¬ v 91 ∨ v 75 ∨ ¬ v 5 ∨ ¬ v 7 ∨ v 6 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b77 : ¬ v 77 := u4x3 h.g6.c1175 b44 b47 b59
  have b45 : v 45 := u6x1 (d1517 v h) b59 b6 b47 b87 b44
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b46 : ¬ v 46 := u4x3 h.g0.c117 (neg2 b5) (neg2 b7) (neg2 b45)
  exact u3x3 h.g8.c1435 (neg2 b91) (neg2 b76) b46

theorem d2297 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 74 ∨ ¬ v 19 ∨ ¬ v 18 ∨ ¬ v 7 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b37 : ¬ v 37 := u3x0 (d1785 v h) (neg2 b39) (neg2 b7)
  have b40 : ¬ v 40 := u4x3 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39)
  exact u4x4 h.g5.c1067 b37 b40 b59 (neg2 b74)

theorem d2298 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 30 ∨ ¬ v 26 ∨ ¬ v 54 ∨ ¬ v 24 ∨ ¬ v 12 ∨ v 63 ∨ ¬ v 5 ∨ ¬ v 7 ∨ v 6 ∨ v 59 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b31 : ¬ v 31 := u3x0 (d1778 v h) (neg2 b5) (neg2 b30)
  have b52 : ¬ v 52 := u4x2 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b54)
  have b79 : ¬ v 79 := u3x1 h.g7.c1411 (neg2 b88) b52
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b66 : ¬ v 66 := u2x0 (d1880 v h) b23
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b75 : ¬ v 75 := u3x0 (d1712 v h) (neg2 b30) (neg2 b29)
  have b72 : ¬ v 72 := u3x0 (d2150 v h) (neg2 b30) (neg2 b29)
  have b34 : ¬ v 34 := u3x0 (d1817 v h) (neg2 b12) (neg2 b29)
  have b55 : v 55 := u5x2 (d1990 v h) b52 (neg2 b88) b63 b78
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b65 : v 65 := u4x3 h.g5.c982 b31 (neg2 b69) b34
  have b18 : v 18 := u4x0 h.g4.c809 b66 (neg2 b64) (neg2 b65)
  have b19 : v 19 := u5x1 (d2216 v h) (neg2 b65) (neg2 b64) (neg2 b30) (neg2 b29)
  have b53 : ¬ v 53 := u4x2 h.g1.c373 (neg2 b18) (neg2 b19) (neg2 b54)
  have b92 : ¬ v 92 := u3x0 h.g8.c1444 (neg2 b80) b53
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b73 : ¬ v 73 := u5x0 (d2227 v h) (neg2 b88) (neg2 b5) (neg2 b7) (neg2 b91)
  have b47 : ¬ v 47 := u8x0 (d2220 v h) (neg2 b54) (neg2 b55) (neg2 b18) (neg2 b91) (neg2 b19) b75 b66
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b44 : v 44 := u8x0 (d2296 v h) b47 (neg2 b91) b75 (neg2 b5) (neg2 b7) b6 b59
  have b46 : ¬ v 46 := u3x2 (d1791 v h) (neg2 b44) (neg2 b7)
  have b48 : v 48 := u5x3 (d2163 v h) b46 (neg2 b91) b75 b66
  have b39 : ¬ v 39 := u6x0 (d2297 v h) (neg2 b74) (neg2 b19) (neg2 b18) (neg2 b7) b59
  have b41 : v 41 := u4x2 h.g6.c1109 b39 b66 (neg2 b74)
  have b40 : ¬ v 40 := u8x2 (d2229 v h) (neg2 b54) (neg2 b41) (neg2 b88) (neg2 b26) (neg2 b24) b78 b63
  have b37 : ¬ v 37 := u4x0 h.g3.c535 (neg2 b41) (neg2 b44) (neg2 b48)
  exact u4x4 h.g5.c1067 b37 b40 b59 (neg2 b74)

theorem d2299 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 46 ∨ ¬ v 40 ∨ ¬ v 34 ∨ ¬ v 91 ∨ ¬ v 41 ∨ v 66 ∨ ¬ v 30 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b48 : v 48 := u5x3 (d2163 v h) b46 (neg2 b91) b75 b66
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b44 : ¬ v 44 := u4x2 h.g2.c493 (neg2 b30) (neg2 b34) (neg2 b48)
  have b47 : ¬ v 47 := u4x2 h.g3.c544 (neg2 b40) (neg2 b41) (neg2 b48)
  exact u4x4 h.g6.c1175 b44 b47 b59 (neg2 b77)

theorem d2300 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b51 : v 51 := u2x1 (d1884 v h) (neg2 b78)
  have b50 : v 50 := u2x1 (d1878 v h) (neg2 b78)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  exact u4x4 h.g3.c568 (neg2 b43) (neg2 b44) (neg2 b50) (neg2 b51)

theorem d2301 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 6 ∨ ¬ v 5 ∨ ¬ v 65 ∨ ¬ v 18 ∨ ¬ v 7 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b63 : ¬ v 63 := u2x0 (d1879 v h) b16
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b45 : ¬ v 45 := u4x2 h.g0.c117 (neg2 b5) (neg2 b7) (neg2 b46)
  have b44 : ¬ v 44 := u3x0 (d1791 v h) (neg2 b7) (neg2 b46)
  exact u9x9 (d1530 v h) b59 b6 b45 b16 (neg2 b46) b44 (neg2 b65) b87 (neg2 b18)

theorem d2302 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 78 ∨ ¬ v 88 ∨ ¬ v 60 ∨ ¬ v 34 ∨ ¬ v 91 ∨ v 63 ∨ ¬ v 30 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b52 : ¬ v 52 := u7x2 (d2232 v h) (neg2 b60) b78 b54 (neg2 b88) b59 (neg2 b91)
  have b79 : ¬ v 79 := u3x1 h.g7.c1411 (neg2 b88) b52
  have b55 : v 55 := u5x2 (d1990 v h) b52 (neg2 b88) b63 b78
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b51 : ¬ v 51 := u4x2 h.g2.c514 (neg2 b30) (neg2 b34) (neg2 b55)
  exact u4x4 h.g6.c1283 b51 b54 b59 (neg2 b80)

theorem d2303 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 88 ∨ ¬ v 60 ∨ ¬ v 40 ∨ ¬ v 34 ∨ ¬ v 91 ∨ ¬ v 41 ∨ ¬ v 67 ∨ v 63 ∨ v 66 ∨ ¬ v 30 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b5 : v 5 := u3x2 h.g7.c1405 (neg2 b88) (neg2 b60)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b75 : v 75 := u9x0 (d2299 v h) b46 (neg2 b40) (neg2 b34) (neg2 b91) (neg2 b41) b66 (neg2 b30) b59
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b54 : v 54 := u9x0 (d2302 v h) b78 (neg2 b88) (neg2 b60) (neg2 b34) (neg2 b91) b63 (neg2 b30) b59
  have b48 : ¬ v 48 := u4x3 h.g2.c493 (neg2 b30) (neg2 b34) (neg2 b44)
  have b26 : ¬ v 26 := u8x4 (d2229 v h) (neg2 b54) (neg2 b41) (neg2 b40) (neg2 b88) (neg2 b24) b78 b63
  have b68 : v 68 := u4x3 h.g6.c1216 b46 b66 b48
  exact u4x4 h.g4.c881 b23 b26 (neg2 b67) (neg2 b68)

theorem d2304 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 60 ∨ ¬ v 40 ∨ ¬ v 34 ∨ ¬ v 91 ∨ ¬ v 41 ∨ ¬ v 67 ∨ ¬ v 19 ∨ ¬ v 18 ∨ v 66 ∨ ¬ v 30 ∨ ¬ v 7 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b63 : ¬ v 63 := u2x0 (d1879 v h) b16
  have b5 : v 5 := u3x2 h.g7.c1405 (neg2 b88) (neg2 b60)
  have b46 : v 46 := u12x0 (d2303 v h) (neg2 b88) (neg2 b60) (neg2 b40) (neg2 b34) (neg2 b91) (neg2 b41) (neg2 b67) b63 b66 (neg2 b30) b59
  have b45 : ¬ v 45 := u4x2 h.g0.c117 (neg2 b5) (neg2 b7) (neg2 b46)
  have b44 : ¬ v 44 := u3x0 (d1791 v h) (neg2 b7) (neg2 b46)
  have b47 : ¬ v 47 := u4x3 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b46)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b77 : ¬ v 77 := u4x3 h.g6.c1175 b44 b47 b59
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d2305 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 39 ∨ ¬ v 19 ∨ ¬ v 18 ∨ v 29 ∨ v 66 ∨ ¬ v 30 ∨ ¬ v 7 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b63 : ¬ v 63 := u2x0 (d1879 v h) b16
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b32 : ¬ v 32 := u3x1 (d1779 v h) (neg2 b7) (neg2 b30)
  have b92 : ¬ v 92 := u3x0 h.g8.c1442 (neg2 b74) b39
  have b67 : v 67 := u4x2 h.g6.c1103 b39 b66 (neg2 b74)
  have b41 : v 41 := u4x2 h.g6.c1109 b39 b66 (neg2 b74)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b34 : v 34 := u4x2 h.g5.c1001 b32 b66 (neg2 b71)
  have b37 : ¬ v 37 := u4x2 h.g2.c472 (neg2 b30) (neg2 b34) (neg2 b41)
  have b40 : v 40 := u4x1 h.g5.c1067 b37 b59 (neg2 b74)
  have b33 : ¬ v 33 := u4x0 h.g2.c481 (neg2 b34) (neg2 b40) (neg2 b41)
  have b60 : v 60 := u4x2 h.g5.c932 b29 b33 (neg2 b71)
  have b88 : ¬ v 88 := u13x0 (d2304 v h) (neg2 b60) (neg2 b40) (neg2 b34) (neg2 b91) (neg2 b41) (neg2 b67) (neg2 b19) (neg2 b18) b66 (neg2 b30) (neg2 b7) b59
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b31 : v 31 := u3x2 h.g7.c1416 (neg2 b89) (neg2 b71)
  have b38 : v 38 := u3x2 h.g7.c1417 (neg2 b89) (neg2 b74)
  exact u4x4 h.g2.c476 (neg2 b31) (neg2 b34) (neg2 b38) (neg2 b41)

theorem d2307 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 65 ∨ ¬ v 92 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b19 : v 19 := u4x1 h.g4.c797 b16 b59 (neg2 b65)
  have b44 : ¬ v 44 := u3x0 (d1791 v h) (neg2 b7) (neg2 b46)
  have b47 : ¬ v 47 := u4x3 h.g1.c352 (neg2 b18) (neg2 b19) (neg2 b46)
  have b6 : v 6 := u7x1 (d2301 v h) (neg2 b46) (neg2 b5) (neg2 b65) (neg2 b18) (neg2 b7) b59
  have b61 : v 61 := u4x3 h.g6.c1174 b44 b47 b59
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  exact u3x3 h.g8.c1439 (neg2 b92) (neg2 b61) b8

theorem d2308 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 5 ∨ ¬ v 7 ∨ v 12 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u3x2 h.g8.c1439 (neg2 b92) (neg2 b61)
  have b6 : v 6 := u3x2 (d1862 v h) (neg2 b61) b12
  exact u4x4 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d2311 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 70 ∨ ¬ v 19 ∨ ¬ v 18 ∨ v 61 ∨ ¬ v 92 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b33 : v 33 := u4x1 h.g5.c958 b30 b59 b61
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b32 : ¬ v 32 := u4x2 h.g1.c310 (neg2 b18) (neg2 b19) (neg2 b33)
  exact u3x3 h.g8.c1441 (neg2 b92) (neg2 b71) b32

theorem d2312 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 29 ∨ ¬ v 34 ∨ v 47 ∨ ¬ v 44 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b11 : ¬ v 11 := u3x0 (d1781 v h) (neg2 b30) (neg2 b34)
  have b48 : ¬ v 48 := u4x3 h.g2.c493 (neg2 b30) (neg2 b34) (neg2 b44)
  have b43 : ¬ v 43 := u4x2 h.g2.c484 (neg2 b29) (neg2 b30) (neg2 b44)
  have b62 : ¬ v 62 := u3x0 (d1844 v h) b5 b11
  exact u4x4 h.g6.c1153 b43 b47 b48 b62

theorem d2315 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 26 ∨ ¬ v 35 ∨ v 63 ∨ ¬ v 24 ∨ ¬ v 34 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : ¬ v 41 := u4x3 h.g2.c481 (neg2 b33) (neg2 b34) (neg2 b40)
  have b42 : ¬ v 42 := u4x3 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b40)
  have b38 : ¬ v 38 := u4x2 h.g2.c412 (neg2 b24) (neg2 b26) (neg2 b40)
  exact u4x4 h.g5.c1083 b38 b63 b41 b42

theorem d2318 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 43 ∨ ¬ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  exact u4x4 h.g2.c421 (neg2 b22) (neg2 b23) (neg2 b43) (neg2 b44)

theorem d2322 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 64 ∨ v 65 ∨ ¬ v 5 ∨ v 61 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b37 : v 37 := u4x0 h.g5.c1066 b40 b59 b61
  have b38 : v 38 := u4x0 h.g6.c1093 b40 b64 b65
  exact u3x3 (d1784 v h) (neg2 b37) (neg2 b38) (neg2 b5)

theorem d2324 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ v 49 ∨ ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 32 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b48 : ¬ v 48 := u4x3 h.g2.c502 (neg2 b33) (neg2 b34) (neg2 b47)
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  exact u4x4 h.g6.c1218 b46 b66 b48 b49

theorem d2325 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 62 ∨ ¬ v 92 ∨ ¬ v 34 ∨ ¬ v 32 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b77 : v 77 := u4x2 (d1645 v h) b43 b47 b62
  have b48 : v 48 := u4x2 h.g6.c1153 b43 b47 b62
  have b46 : v 46 := u3x2 h.g8.c1443 (neg2 b92) (neg2 b77)
  exact u4x4 h.g2.c500 (neg2 b32) (neg2 b34) (neg2 b46) (neg2 b48)

theorem d2326 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 47 ∨ ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 32 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : v 49 := u6x1 (d2324 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b55 : ¬ v 55 := u4x3 h.g3.c523 (neg2 b33) (neg2 b34) (neg2 b54)
  have b53 : ¬ v 53 := u4x2 h.g3.c520 (neg2 b32) (neg2 b33) (neg2 b54)
  have b56 : ¬ v 56 := u4x3 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b54)
  exact u4x4 h.g7.c1326 b53 b66 b55 b56

theorem d2327 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 50 ∨ ¬ v 16 ∨ v 59 ∨ ¬ v 92 ∨ v 54 ∨ ¬ v 34 ∨ ¬ v 32 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b51 : ¬ v 51 := u4x3 h.g1.c358 (neg2 b15) (neg2 b16) (neg2 b50)
  have b78 : ¬ v 78 := u2x0 (d1884 v h) b51
  have b61 : v 61 := u4x3 h.g6.c1282 b51 b54 b59
  have b80 : ¬ v 80 := u4x3 h.g6.c1283 b51 b54 b59
  have b8 : v 8 := u3x2 h.g8.c1439 (neg2 b92) (neg2 b61)
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b12 : ¬ v 12 := u4x1 h.g0.c206 (neg2 b8) (neg2 b32) (neg2 b34)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b6 : v 6 := u3x2 (d1861 v h) b12 b65
  have b52 : v 52 := u4x0 h.g7.c1312 b54 (neg2 b79) b65
  exact u3x3 (d1832 v h) (neg2 b52) (neg2 b6) (neg2 b50)

theorem d2328 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 47 ∨ ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 32 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : v 49 := u6x1 (d2324 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b18 : ¬ v 18 := u4x0 h.g1.c310 (neg2 b19) (neg2 b32) (neg2 b33)
  have b20 : ¬ v 20 := u4x1 h.g1.c313 (neg2 b19) (neg2 b33) (neg2 b34)
  have b21 : ¬ v 21 := u4x1 h.g1.c356 (neg2 b19) (neg2 b47) (neg2 b49)
  exact u4x4 h.g4.c813 b18 b66 b20 b21

theorem d2329 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 21 ∨ ¬ v 15 ∨ ¬ v 50 ∨ v 19 ∨ v 54 ∨ ¬ v 49 ∨ v 46 ∨ v 48 ∨ ¬ v 34 ∨ ¬ v 32 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b16 : v 16 := u4x0 h.g4.c798 b19 b59 b21
  have b92 : ¬ v 92 := u8x4 (d2327 v h) (neg2 b15) (neg2 b50) (neg2 b16) b59 b54 (neg2 b34) (neg2 b32)
  have b51 : ¬ v 51 := u4x3 h.g1.c358 (neg2 b15) (neg2 b16) (neg2 b50)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b56 : v 56 := u4x3 h.g7.c1284 b51 b54 b59
  have b75 : v 75 := u5x2 (d2163 v h) b46 (neg2 b91) b48 b66
  have b43 : ¬ v 43 := u4x0 h.g3.c573 (neg2 b49) (neg2 b50) (neg2 b56)
  exact u2x2 (d1877 v h) (neg2 b75) b43

theorem d2330 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ ¬ v 59 ∨ v 55 ∨ v 18 ∨ ¬ v 50 ∨ v 54 ∨ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : ¬ v 78 := u2x0 (d1884 v h) b51
  have b61 : v 61 := u4x3 h.g7.c1288 b51 b54 b55
  have b80 : ¬ v 80 := u4x3 h.g7.c1289 b51 b54 b55
  have b8 : v 8 := u3x2 (d1868 v h) (neg2 b59) (neg2 b61)
  have b6 : v 6 := u3x2 (d1859 v h) (neg2 b61) (neg2 b59)
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  have b91 : ¬ v 91 := u3x0 h.g8.c1436 (neg2 b79) b53
  have b65 : v 65 := u4x3 h.g7.c1312 b52 b54 (neg2 b79)
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  exact u3x3 h.g8.c1440 (neg2 b92) (neg2 b65) b18

theorem d2337 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 51 ∨ ¬ v 59 ∨ v 54 ∨ ¬ v 49 ∨ v 46 ∨ v 48 ∨ ¬ v 34 ∨ ¬ v 32 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : ¬ v 78 := u2x0 (d1884 v h) b51
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b14 : v 14 := u3x0 (d1860 v h) (neg2 b59) b6
  have b61 : ¬ v 61 := u3x0 (d1859 v h) (neg2 b59) b6
  have b43 : ¬ v 43 := u3x0 (d1830 v h) (neg2 b49) (neg2 b14)
  have b79 : ¬ v 79 := u4x2 h.g7.c1285 b51 b54 b61
  have b55 : v 55 := u4x2 h.g7.c1288 b51 b54 b61
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b53 : ¬ v 53 := u4x2 h.g3.c521 (neg2 b32) (neg2 b34) (neg2 b55)
  have b91 : ¬ v 91 := u5x1 (d2163 v h) b46 b75 b48 b66
  have b92 : ¬ v 92 := u3x0 h.g8.c1444 (neg2 b80) b53
  exact u3x3 h.g7.c1420 b90 b91 b92

theorem d2338 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 51 ∨ ¬ v 50 ∨ v 54 ∨ ¬ v 49 ∨ v 46 ∨ v 48 ∨ ¬ v 34 ∨ ¬ v 32 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : ¬ v 78 := u2x0 (d1884 v h) b51
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b43 : ¬ v 43 := u3x0 (d1830 v h) (neg2 b49) (neg2 b14)
  have b56 : ¬ v 56 := u3x0 (d1836 v h) (neg2 b14) (neg2 b50)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b79 : ¬ v 79 := u4x2 h.g7.c1287 b51 b54 b56
  have b55 : v 55 := u4x2 h.g7.c1290 b51 b54 b56
  have b91 : ¬ v 91 := u5x1 (d2163 v h) b46 b75 b48 b66
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b53 : ¬ v 53 := u4x2 h.g3.c521 (neg2 b32) (neg2 b34) (neg2 b55)
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  exact u3x3 h.g8.c1444 (neg2 b92) (neg2 b80) b53

theorem d2339 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ ¬ v 50 ∨ ¬ v 59 ∨ v 21 ∨ ¬ v 15 ∨ v 54 ∨ ¬ v 49 ∨ v 46 ∨ v 48 ∨ ¬ v 34 ∨ ¬ v 32 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b14 : ¬ v 14 := u10x0 (d2338 v h) b51 (neg2 b50) b54 (neg2 b49) b46 b48 (neg2 b34) (neg2 b32) b66
  have b8 : v 8 := u3x2 (d1869 v h) (neg2 b59) b14
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b20 : v 20 := u4x2 h.g4.c813 b18 b66 b21
  have b55 : v 55 := u7x2 (d2330 v h) b51 (neg2 b59) b18 (neg2 b50) b54 b90
  exact u4x4 h.g1.c362 (neg2 b15) (neg2 b20) (neg2 b50) (neg2 b55)

theorem d2340 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 59 ∨ v 21 ∨ ¬ v 15 ∨ ¬ v 47 ∨ ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 32 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b49 : v 49 := u6x1 (d2324 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  have b48 : ¬ v 48 := u4x3 h.g2.c502 (neg2 b33) (neg2 b34) (neg2 b47)
  have b68 : v 68 := u4x3 h.g6.c1216 b46 b66 b48
  have b19 : ¬ v 19 := u6x0 (d2328 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b54 : ¬ v 54 := u6x0 (d2326 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b51 : v 51 := u12x0 (d2339 v h) (neg2 b50) (neg2 b59) b21 (neg2 b15) b54 (neg2 b49) b46 b48 (neg2 b34) (neg2 b32) b66
  have b63 : ¬ v 63 := u3x0 (d2263 v h) (neg2 b50) (neg2 b51)
  have b16 : ¬ v 16 := u4x1 h.g1.c358 (neg2 b15) (neg2 b50) (neg2 b51)
  have b20 : v 20 := u4x2 h.g4.c804 b16 b19 b21
  have b64 : ¬ v 64 := u4x2 h.g4.c801 b16 b19 b21
  have b18 : ¬ v 18 := u4x0 h.g1.c311 (neg2 b20) (neg2 b32) (neg2 b34)
  have b31 : v 31 := u4x0 h.g5.c969 b63 b64 b35
  have b24 : v 24 := u4x0 h.g4.c887 b63 b64 (neg2 b68)
  have b67 : v 67 := u4x2 h.g4.c807 b18 b66 b21
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b22 : v 22 := u4x0 h.g4.c854 b26 (neg2 b67) (neg2 b68)
  have b23 : v 23 := u4x0 h.g4.c881 b26 (neg2 b67) (neg2 b68)
  exact u4x4 h.g2.c442 (neg2 b22) (neg2 b23) (neg2 b50) (neg2 b51)

theorem d2342 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 7 ∨ v 53 ∨ v 50 ∨ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b62 : ¬ v 62 := u3x1 h.g8.c1438 (neg2 b92) b7
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  exact u4x4 (d1595 v h) b50 b62 b80 b54

theorem d2344 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 51 ∨ v 50 ∨ v 54 ∨ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b53 : ¬ v 53 := u4x3 h.g1.c365 (neg2 b16) (neg2 b18) (neg2 b51)
  have b7 : ¬ v 7 := u3x0 (d1767 v h) (neg2 b16) (neg2 b18)
  have b92 : ¬ v 92 := u5x0 (d2342 v h) b7 b53 b50 b54
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b60 : ¬ v 60 := u3x1 h.g8.c1430 (neg2 b91) b7
  have b79 : ¬ v 79 := u3x1 h.g8.c1436 (neg2 b91) b53
  exact u4x4 (d1672 v h) b50 b54 b79 b60

theorem d2345 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 45 ∨ v 63 ∨ ¬ v 49 ∨ v 46 ∨ v 48 ∨ ¬ v 47 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b68 : v 68 := u4x3 h.g6.c1216 b46 b66 b48
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b75 : v 75 := u5x2 (d2163 v h) b46 (neg2 b91) b48 b66
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b28 : ¬ v 28 := u4x1 h.g2.c435 (neg2 b24) (neg2 b45) (neg2 b49)
  have b26 : ¬ v 26 := u4x1 h.g2.c433 (neg2 b24) (neg2 b45) (neg2 b47)
  have b23 : ¬ v 23 := u4x0 h.g2.c427 (neg2 b24) (neg2 b44) (neg2 b45)
  exact u4x4 h.g4.c882 b23 b26 (neg2 b67) b28

theorem d2347 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 8 ∨ v 65 ∨ ¬ v 45 ∨ ¬ v 92 ∨ v 54 ∨ ¬ v 49 ∨ ¬ v 34 ∨ ¬ v 32 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b12 : ¬ v 12 := u4x1 h.g0.c206 (neg2 b8) (neg2 b32) (neg2 b34)
  have b6 : v 6 := u3x2 (d1861 v h) b12 b65
  have b52 : ¬ v 52 := u8x0 (d1542 v h) b78 (neg2 b45) b66 (neg2 b49) (neg2 b6) (neg2 b8) (neg2 b92)
  have b55 : v 55 := u4x2 h.g7.c1315 b52 b54 b65
  have b79 : ¬ v 79 := u4x2 h.g7.c1312 b52 b54 b65
  have b53 : ¬ v 53 := u4x2 h.g3.c521 (neg2 b32) (neg2 b34) (neg2 b55)
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  exact u3x3 h.g8.c1444 (neg2 b92) (neg2 b80) b53

theorem d2348 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 92 ∨ v 16 ∨ ¬ v 47 ∨ ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 32 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : ¬ v 63 := u2x0 (d1879 v h) b16
  have b49 : v 49 := u6x1 (d2324 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b19 : ¬ v 19 := u6x0 (d2328 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b54 : ¬ v 54 := u6x0 (d2326 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b64 : v 64 := u4x2 h.g5.c969 b31 b63 b35
  have b65 : ¬ v 65 := u4x3 h.g4.c800 b16 b19 (neg2 b64)
  have b61 : v 61 := u4x3 h.g4.c799 b16 b19 (neg2 b64)
  have b8 : v 8 := u3x2 h.g8.c1439 (neg2 b92) (neg2 b61)
  have b12 : ¬ v 12 := u4x1 h.g0.c206 (neg2 b8) (neg2 b32) (neg2 b34)
  have b6 : v 6 := u3x2 (d1861 v h) b12 b65
  have b78 : v 78 := u10x0 (d2347 v h) (neg2 b8) b65 (neg2 b45) (neg2 b92) b54 (neg2 b49) (neg2 b34) (neg2 b32) b66
  have b50 : v 50 := u2x1 (d1878 v h) (neg2 b78)
  have b11 : ¬ v 11 := u7x2 (d1537 v h) (neg2 b50) (neg2 b6) b65 b63 (neg2 b8) (neg2 b92)
  have b5 : v 5 := u3x0 (d1843 v h) b11 b65
  have b7 : ¬ v 7 := u5x2 (d2308 v h) (neg2 b61) (neg2 b5) b12 (neg2 b92)
  have b13 : ¬ v 13 := u4x1 h.g0.c120 (neg2 b5) (neg2 b45) (neg2 b49)
  exact u3x3 (d1854 v h) b7 b11 b13

theorem d2349 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 16 ∨ ¬ v 47 ∨ ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 32 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b63 : ¬ v 63 := u2x0 (d1879 v h) b16
  have b19 : ¬ v 19 := u6x0 (d2328 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b48 : ¬ v 48 := u4x3 h.g2.c502 (neg2 b33) (neg2 b34) (neg2 b47)
  have b45 : ¬ v 45 := u8x0 (d2348 v h) (neg2 b92) b16 (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b65 : v 65 := u4x3 h.g6.c1189 b45 b63 b48
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b20 : v 20 := u4x2 h.g4.c803 b16 b19 (neg2 b65)
  exact u4x4 h.g1.c311 (neg2 b18) (neg2 b20) (neg2 b32) (neg2 b34)

theorem d2350 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ ¬ v 47 ∨ ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 32 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : v 49 := u6x1 (d2324 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b19 : ¬ v 19 := u6x0 (d2328 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  have b48 : ¬ v 48 := u4x3 h.g2.c502 (neg2 b33) (neg2 b34) (neg2 b47)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b63 : ¬ v 63 := u2x0 (d1879 v h) b16
  have b92 : ¬ v 92 := u7x0 (d2349 v h) b16 (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b75 : v 75 := u5x2 (d2163 v h) b46 (neg2 b91) b48 b66
  have b45 : ¬ v 45 := u8x1 (d2345 v h) (neg2 b91) b63 (neg2 b49) b46 b48 (neg2 b47) b66
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b65 : v 65 := u4x3 h.g6.c1189 b45 b63 b48
  have b10 : ¬ v 10 := u3x0 (d1828 v h) (neg2 b43) (neg2 b47)
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b64 : ¬ v 64 := u5x4 (d2247 v h) b19 (neg2 b65) (neg2 b44) (neg2 b43)
  have b59 : v 59 := u4x2 h.g4.c797 b16 b19 (neg2 b65)
  have b6 : v 6 := u4x0 h.g4.c720 b10 (neg2 b59) b14
  have b8 : v 8 := u3x2 (d1869 v h) (neg2 b59) b14
  have b31 : v 31 := u4x0 h.g5.c969 b63 b64 b35
  exact u4x4 h.g0.c201 (neg2 b6) (neg2 b8) (neg2 b31) (neg2 b32)

theorem d2351 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 16 ∨ v 35 ∨ v 19 ∨ ¬ v 49 ∨ ¬ v 32 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b13 : ¬ v 13 := u3x1 (d1794 v h) (neg2 b44) (neg2 b49)
  have b21 : ¬ v 21 := u4x1 h.g1.c347 (neg2 b16) (neg2 b44) (neg2 b49)
  have b15 : ¬ v 15 := u4x0 h.g1.c337 (neg2 b16) (neg2 b43) (neg2 b44)
  have b63 : ¬ v 63 := u2x0 (d1873 v h) b15
  have b64 : ¬ v 64 := u4x2 h.g4.c774 b15 b19 b21
  have b60 : v 60 := u4x2 h.g4.c771 b15 b19 b21
  have b31 : v 31 := u4x0 h.g5.c969 b63 b64 b35
  have b5 : v 5 := u3x1 (d1839 v h) b13 b64
  have b7 : v 7 := u3x1 (d1851 v h) b13 (neg2 b60)
  exact u4x4 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31) (neg2 b32)

theorem d2352 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ v 63 ∨ ¬ v 92 ∨ ¬ v 16 ∨ v 35 ∨ ¬ v 68 ∨ v 19 ∨ ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 32 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u2x0 h.g7.c1404 b64
  have b31 : v 31 := u4x0 h.g5.c969 b63 b64 b35
  have b24 : v 24 := u4x0 h.g4.c887 b63 b64 (neg2 b68)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b27 : ¬ v 27 := u4x1 h.g1.c392 (neg2 b24) (neg2 b31) (neg2 b34)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b23 : v 23 := u4x0 h.g4.c884 b26 b27 (neg2 b68)
  have b22 : v 22 := u4x0 h.g4.c857 b26 b27 (neg2 b68)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b15 : ¬ v 15 := u4x0 h.g1.c274 (neg2 b16) (neg2 b22) (neg2 b23)
  have b20 : ¬ v 20 := u4x1 h.g1.c311 (neg2 b18) (neg2 b32) (neg2 b34)
  exact u4x4 h.g4.c776 b15 b19 b20 (neg2 b65)

theorem d2354 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 26 ∨ ¬ v 24 ∨ ¬ v 88 ∨ ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u3x1 (d1772 v h) (neg2 b23) (neg2 b24)
  have b22 : ¬ v 22 := u4x2 h.g1.c274 (neg2 b15) (neg2 b16) (neg2 b23)
  have b60 : ¬ v 60 := u3x1 h.g7.c1405 (neg2 b88) b5
  exact u4x4 h.g4.c851 b22 b26 b60 (neg2 b68)

theorem d2357 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 67 ∨ ¬ v 45 ∨ ¬ v 64 ∨ ¬ v 15 ∨ ¬ v 92 ∨ ¬ v 16 ∨ v 54 ∨ ¬ v 49 ∨ ¬ v 34 ∨ ¬ v 32 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b21 : v 21 := u4x3 h.g4.c810 b18 b66 (neg2 b64)
  have b13 : ¬ v 13 := u3x0 (d1770 v h) (neg2 b21) (neg2 b16)
  have b14 : ¬ v 14 := u3x1 (d1806 v h) (neg2 b21) (neg2 b15)
  have b7 : v 7 := u3x2 (d1848 v h) b13 b67
  have b8 : v 8 := u3x2 (d1866 v h) b67 b14
  have b11 : ¬ v 11 := u4x1 h.g0.c80 (neg2 b7) (neg2 b32) (neg2 b34)
  have b78 : v 78 := u10x0 (d2347 v h) (neg2 b8) b65 (neg2 b45) (neg2 b92) b54 (neg2 b49) (neg2 b34) (neg2 b32) b66
  have b5 : v 5 := u3x0 (d1843 v h) b11 b65
  exact u5x5 (d1512 v h) (neg2 b5) b65 (neg2 b8) (neg2 b7) (neg2 b78)

theorem d2358 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ ¬ v 45 ∨ ¬ v 88 ∨ ¬ v 15 ∨ ¬ v 92 ∨ ¬ v 16 ∨ v 54 ∨ ¬ v 49 ∨ ¬ v 34 ∨ ¬ v 32 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b18 : v 18 := u12x0 (d2357 v h) b67 (neg2 b45) (neg2 b64) (neg2 b15) (neg2 b92) (neg2 b16) b54 (neg2 b49) (neg2 b34) (neg2 b32) b66
  have b7 : ¬ v 7 := u3x0 (d1767 v h) (neg2 b16) (neg2 b18)
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b62 : ¬ v 62 := u3x1 h.g8.c1438 (neg2 b92) b7
  have b13 : v 13 := u3x0 (d1848 v h) b67 b7
  have b14 : v 14 := u3x1 (d1866 v h) b67 b8
  have b5 : ¬ v 5 := u4x0 h.g0.c120 (neg2 b13) (neg2 b45) (neg2 b49)
  have b6 : ¬ v 6 := u4x0 h.g1.c246 (neg2 b14) (neg2 b45) (neg2 b49)
  have b60 : ¬ v 60 := u3x1 h.g7.c1405 (neg2 b88) b5
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  exact u7x7 (d1611 v h) b54 b59 b60 (neg2 b16) b62 (neg2 b15) (neg2 b14)

theorem d2359 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 15 ∨ ¬ v 92 ∨ ¬ v 76 ∨ ¬ v 16 ∨ ¬ v 68 ∨ v 54 ∨ ¬ v 49 ∨ ¬ v 47 ∨ ¬ v 34 ∨ ¬ v 32 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b45 : v 45 := u3x2 h.g7.c1410 (neg2 b88) (neg2 b76)
  have b67 : v 67 := u11x0 (d2358 v h) (neg2 b45) (neg2 b88) (neg2 b15) (neg2 b92) (neg2 b16) b54 (neg2 b49) (neg2 b34) (neg2 b32) b66
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b28 : ¬ v 28 := u4x1 h.g2.c435 (neg2 b24) (neg2 b45) (neg2 b49)
  have b26 : ¬ v 26 := u4x1 h.g2.c433 (neg2 b24) (neg2 b45) (neg2 b47)
  have b23 : v 23 := u4x0 h.g4.c882 b26 (neg2 b67) b28
  exact u7x7 (d2354 v h) (neg2 b23) b26 (neg2 b24) (neg2 b88) (neg2 b15) (neg2 b16) (neg2 b68)

theorem d2360 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 26 ∨ v 28 ∨ ¬ v 15 ∨ ¬ v 16 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b23 : v 23 := u4x0 h.g4.c882 b26 (neg2 b67) b28
  have b22 : v 22 := u4x0 h.g4.c855 b26 (neg2 b67) b28
  exact u4x4 h.g1.c274 (neg2 b15) (neg2 b16) (neg2 b22) (neg2 b23)

theorem d2363 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 50 ∨ v 61 ∨ ¬ v 92 ∨ ¬ v 16 ∨ v 54 ∨ ¬ v 34 ∨ ¬ v 32 ∨ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : ¬ v 7 := u3x0 (d1767 v h) (neg2 b16) (neg2 b18)
  have b51 : ¬ v 51 := u6x2 (d2344 v h) (neg2 b16) (neg2 b18) b50 b54 b90
  have b53 : v 53 := u5x2 (d2342 v h) (neg2 b92) b7 b50 b54
  have b55 : v 55 := u4x2 h.g7.c1288 b51 b54 b61
  exact u4x4 h.g3.c521 (neg2 b32) (neg2 b34) (neg2 b53) (neg2 b55)

theorem d2364 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 13 ∨ v 8 ∨ ¬ v 15 ∨ ¬ v 47 ∨ ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 32 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b16 : v 16 := u6x0 (d2350 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b21 : ¬ v 21 := u3x1 (d1770 v h) (neg2 b13) (neg2 b16)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b48 : ¬ v 48 := u4x3 h.g2.c502 (neg2 b33) (neg2 b34) (neg2 b47)
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  have b49 : v 49 := u6x1 (d2324 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b19 : ¬ v 19 := u6x0 (d2328 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b75 : ¬ v 75 := u6x0 (d2351 v h) (neg2 b16) b35 b19 (neg2 b49) (neg2 b32)
  have b91 : ¬ v 91 := u5x1 (d2163 v h) b46 b75 b48 b66
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b54 : ¬ v 54 := u6x0 (d2326 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b50 : ¬ v 50 := u9x0 (d2340 v h) (neg2 b59) b21 (neg2 b15) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b18 : ¬ v 18 := u9x0 (d2363 v h) b50 b61 (neg2 b92) (neg2 b16) b54 (neg2 b34) (neg2 b32) b90
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b64 : ¬ v 64 := u4x2 h.g4.c810 b18 b66 b21
  have b6 : v 6 := u3x2 (d1855 v h) b65 b64
  have b5 : v 5 := u3x0 (d1837 v h) b65 b64
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d2365 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 8 ∨ ¬ v 15 ∨ ¬ v 47 ∨ ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 32 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b48 : ¬ v 48 := u4x3 h.g2.c502 (neg2 b33) (neg2 b34) (neg2 b47)
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  have b49 : v 49 := u6x1 (d2324 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b19 : ¬ v 19 := u6x0 (d2328 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b16 : v 16 := u6x0 (d2350 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b75 : ¬ v 75 := u6x0 (d2351 v h) (neg2 b16) b35 b19 (neg2 b49) (neg2 b32)
  have b91 : ¬ v 91 := u5x1 (d2163 v h) b46 b75 b48 b66
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b54 : ¬ v 54 := u6x0 (d2326 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b21 : ¬ v 21 := u3x1 (d1770 v h) (neg2 b13) (neg2 b16)
  have b59 : ¬ v 59 := u9x0 (d2364 v h) (neg2 b13) b8 (neg2 b15) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b50 : ¬ v 50 := u12x3 (d2329 v h) b59 b21 (neg2 b15) b19 b54 (neg2 b49) b46 b48 (neg2 b34) (neg2 b32) b66
  have b51 : v 51 := u4x0 h.g6.c1282 b54 b59 b61
  have b18 : ¬ v 18 := u9x0 (d2363 v h) b50 b61 (neg2 b92) (neg2 b16) b54 (neg2 b34) (neg2 b32) b90
  have b56 : ¬ v 56 := u3x2 (d1800 v h) (neg2 b13) (neg2 b51)
  have b20 : v 20 := u4x2 h.g4.c813 b18 b66 b21
  have b55 : v 55 := u4x2 h.g6.c1263 b50 b54 b56
  exact u4x4 h.g1.c367 (neg2 b16) (neg2 b20) (neg2 b51) (neg2 b55)

theorem d2366 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 13 ∨ v 61 ∨ ¬ v 15 ∨ ¬ v 92 ∨ ¬ v 16 ∨ v 19 ∨ v 54 ∨ ¬ v 34 ∨ ¬ v 32 ∨ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b50 : ¬ v 50 := u8x1 (d2327 v h) (neg2 b15) (neg2 b16) b59 (neg2 b92) b54 (neg2 b34) (neg2 b32)
  have b51 : v 51 := u4x0 h.g6.c1282 b54 b59 b61
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b18 : ¬ v 18 := u9x0 (d2363 v h) b50 b61 (neg2 b92) (neg2 b16) b54 (neg2 b34) (neg2 b32) b90
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b60 : v 60 := u8x1 (d1584 v h) b54 b50 b65 b61 b18 b19 (neg2 b16)
  have b5 : v 5 := u3x0 (d1842 v h) b13 (neg2 b60)
  have b7 : v 7 := u3x1 (d1851 v h) b13 (neg2 b60)
  have b52 : ¬ v 52 := u3x1 (d1796 v h) (neg2 b5) (neg2 b51)
  have b53 : ¬ v 53 := u3x2 (d1797 v h) (neg2 b51) (neg2 b7)
  have b79 : ¬ v 79 := u4x2 h.g7.c1312 b52 b54 b65
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  exact u3x3 h.g8.c1448 b78 b79 b80

theorem d2367 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 15 ∨ ¬ v 47 ∨ ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 32 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b48 : ¬ v 48 := u4x3 h.g2.c502 (neg2 b33) (neg2 b34) (neg2 b47)
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  have b49 : v 49 := u6x1 (d2324 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b19 : ¬ v 19 := u6x0 (d2328 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b16 : v 16 := u6x0 (d2350 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b75 : ¬ v 75 := u6x0 (d2351 v h) (neg2 b16) b35 b19 (neg2 b49) (neg2 b32)
  have b91 : ¬ v 91 := u5x1 (d2163 v h) b46 b75 b48 b66
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b54 : ¬ v 54 := u6x0 (d2326 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b13 : ¬ v 13 := u8x0 (d2365 v h) b8 (neg2 b15) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b59 : v 59 := u11x0 (d2366 v h) b13 b61 (neg2 b15) (neg2 b92) (neg2 b16) b19 b54 (neg2 b34) (neg2 b32) b90
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b10 : ¬ v 10 := u4x0 h.g1.c251 (neg2 b14) (neg2 b47) (neg2 b49)
  have b21 : ¬ v 21 := u3x0 (d1806 v h) (neg2 b14) (neg2 b15)
  have b50 : ¬ v 50 := u9x0 (d2340 v h) (neg2 b59) b21 (neg2 b15) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b18 : ¬ v 18 := u9x0 (d2363 v h) b50 b61 (neg2 b92) (neg2 b16) b54 (neg2 b34) (neg2 b32) b90
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b60 : v 60 := u8x1 (d1584 v h) b54 b50 b65 b61 b18 b19 (neg2 b16)
  have b64 : ¬ v 64 := u4x2 h.g4.c810 b18 b66 b21
  have b6 : v 6 := u4x0 h.g4.c718 b10 (neg2 b59) b65
  have b5 : v 5 := u3x0 (d1842 v h) b13 (neg2 b60)
  have b7 : v 7 := u3x1 (d1851 v h) b13 (neg2 b60)
  have b52 : v 52 := u4x0 h.g7.c1309 b54 b64 b65
  have b53 : ¬ v 53 := u4x3 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b52)
  have b56 : ¬ v 56 := u4x3 h.g1.c267 (neg2 b6) (neg2 b14) (neg2 b52)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b79 : ¬ v 79 := u4x2 h.g6.c1260 b50 b54 b56
  exact u3x3 h.g8.c1448 b78 b79 b80

theorem d2368 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 7 ∨ ¬ v 92 ∨ v 54 ∨ ¬ v 34 ∨ ¬ v 32 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : ¬ v 62 := u3x1 h.g8.c1438 (neg2 b92) b7
  have b53 : v 53 := u5x2 (d2342 v h) (neg2 b92) b7 b50 b54
  have b55 : v 55 := u4x2 h.g6.c1261 b50 b54 b62
  exact u4x4 h.g3.c521 (neg2 b32) (neg2 b34) (neg2 b53) (neg2 b55)

theorem d2369 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 47 ∨ ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 32 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b48 : ¬ v 48 := u4x3 h.g2.c502 (neg2 b33) (neg2 b34) (neg2 b47)
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  have b49 : v 49 := u6x1 (d2324 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b19 : ¬ v 19 := u6x0 (d2328 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b16 : v 16 := u6x0 (d2350 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b75 : ¬ v 75 := u6x0 (d2351 v h) (neg2 b16) b35 b19 (neg2 b49) (neg2 b32)
  have b91 : ¬ v 91 := u5x1 (d2163 v h) b46 b75 b48 b66
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b77 : ¬ v 77 := u4x3 h.g6.c1217 b46 b66 b48
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b68 : v 68 := u4x3 h.g6.c1216 b46 b66 b48
  have b54 : ¬ v 54 := u6x0 (d2326 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b88 : ¬ v 88 := u12x0 (d2359 v h) (neg2 b15) (neg2 b92) (neg2 b76) (neg2 b16) (neg2 b68) b54 (neg2 b49) (neg2 b47) (neg2 b34) (neg2 b32) b66
  have b8 : v 8 := u7x0 (d2367 v h) (neg2 b15) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b12 : ¬ v 12 := u4x1 h.g0.c206 (neg2 b8) (neg2 b32) (neg2 b34)
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b65 : ¬ v 65 := u3x1 h.g8.c1440 (neg2 b92) b18
  have b89 : ¬ v 89 := u2x0 h.g7.c1412 b65
  have b6 : v 6 := u3x2 (d1861 v h) b12 b65
  have b87 : v 87 := u3x0 h.g7.c1395 b88 b89
  have b63 : v 63 := u2x1 h.g7.c1396 (neg2 b87)
  have b5 : v 5 := u2x1 (d1885 v h) (neg2 b87)
  have b7 : ¬ v 7 := u4x1 h.g0.c12 (neg2 b5) (neg2 b6) (neg2 b8)
  have b50 : v 50 := u6x0 (d2368 v h) b7 (neg2 b92) b54 (neg2 b34) (neg2 b32)
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  have b64 : ¬ v 64 := u6x0 (d1950 v h) b18 b53 (neg2 b63) b90 (neg2 b50)
  exact u4x4 h.g7.c1309 b52 b54 b64 b65

theorem d2370 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 7 ∨ ¬ v 45 ∨ v 65 ∨ ¬ v 92 ∨ v 54 ∨ ¬ v 49 ∨ ¬ v 34 ∨ ¬ v 32 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b11 : ¬ v 11 := u4x1 h.g0.c80 (neg2 b7) (neg2 b32) (neg2 b34)
  have b5 : v 5 := u3x0 (d1843 v h) b11 b65
  have b78 : v 78 := u10x0 (d2347 v h) (neg2 b8) b65 (neg2 b45) (neg2 b92) b54 (neg2 b49) (neg2 b34) (neg2 b32) b66
  exact u5x5 (d1512 v h) (neg2 b5) b65 (neg2 b8) (neg2 b7) (neg2 b78)

theorem d2371 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 79 ∨ ¬ v 7 ∨ v 65 ∨ v 63 ∨ ¬ v 16 ∨ v 35 ∨ v 54 ∨ ¬ v 34 ∨ ¬ v 32 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b11 : ¬ v 11 := u4x1 h.g0.c80 (neg2 b7) (neg2 b32) (neg2 b34)
  have b5 : v 5 := u3x0 (d1843 v h) b11 b65
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 h.g7.c1412 b65
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b50 : v 50 := u2x1 (d1878 v h) (neg2 b78)
  have b51 : v 51 := u2x1 (d1884 v h) (neg2 b78)
  have b52 : ¬ v 52 := u3x1 (d1796 v h) (neg2 b5) (neg2 b51)
  have b53 : ¬ v 53 := u3x2 (d1797 v h) (neg2 b51) (neg2 b7)
  have b55 : v 55 := u4x2 h.g7.c1315 b52 b54 b65
  have b59 : ¬ v 59 := u11x5 (d2273 v h) (neg2 b7) b79 (neg2 b5) b53 (neg2 b34) (neg2 b88) (neg2 b32) b66 b63 (neg2 b16)
  exact u8x8 (d2272 v h) b59 (neg2 b88) b35 (neg2 b55) (neg2 b32) (neg2 b50) (neg2 b16) (neg2 b51)

theorem d2372 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 32 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b48 : ¬ v 48 := u4x3 h.g2.c502 (neg2 b33) (neg2 b34) (neg2 b47)
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  have b49 : v 49 := u6x1 (d2324 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b54 : ¬ v 54 := u6x0 (d2326 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b19 : ¬ v 19 := u6x0 (d2328 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b68 : v 68 := u4x3 h.g6.c1216 b46 b66 b48
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b16 : v 16 := u6x0 (d2350 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b75 : ¬ v 75 := u6x0 (d2351 v h) (neg2 b16) b35 b19 (neg2 b49) (neg2 b32)
  have b91 : ¬ v 91 := u5x1 (d2163 v h) b46 b75 b48 b66
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b15 : ¬ v 15 := u6x0 (d2369 v h) (neg2 b47) (neg2 b33) (neg2 b34) (neg2 b32) b66
  have b63 : ¬ v 63 := u2x0 (d1873 v h) b15
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b64 : v 64 := u10x0 (d2352 v h) b63 (neg2 b92) (neg2 b16) b35 (neg2 b68) b19 (neg2 b33) (neg2 b34) (neg2 b32)
  have b65 : ¬ v 65 := u4x3 h.g4.c773 b15 b19 (neg2 b64)
  have b62 : v 62 := u4x3 h.g4.c772 b15 b19 (neg2 b64)
  have b89 : ¬ v 89 := u2x0 h.g7.c1412 b65
  have b45 : v 45 := u4x0 h.g6.c1189 b63 b48 b65
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b11 : ¬ v 11 := u4x1 h.g0.c80 (neg2 b7) (neg2 b32) (neg2 b34)
  have b5 : v 5 := u3x0 (d1843 v h) b11 b65
  have b8 : ¬ v 8 := u10x0 (d2370 v h) (neg2 b7) (neg2 b45) b65 (neg2 b92) b54 (neg2 b49) (neg2 b34) (neg2 b32) b66
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b79 : ¬ v 79 := u5x0 (d1617 v h) b54 (neg2 b88) b61 (neg2 b5)
  have b78 : ¬ v 78 := u11x0 (d2371 v h) b79 (neg2 b7) b65 b63 (neg2 b16) b35 b54 (neg2 b34) (neg2 b32) b66
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b53 : v 53 := u3x2 h.g8.c1444 (neg2 b92) (neg2 b80)
  have b52 : ¬ v 52 := u4x2 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b53)
  have b55 : ¬ v 55 := u4x3 h.g3.c521 (neg2 b32) (neg2 b34) (neg2 b53)
  exact u4x4 h.g7.c1315 b52 b54 b55 b65

theorem d2373 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 65 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 54 ∨ ¬ v 34 ∨ ¬ v 32 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b52 : ¬ v 52 := u4x2 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b53)
  have b55 : ¬ v 55 := u4x3 h.g3.c521 (neg2 b32) (neg2 b34) (neg2 b53)
  exact u4x4 h.g7.c1315 b52 b54 b55 b65

theorem d2374 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 92 ∨ ¬ v 34 ∨ ¬ v 32 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b8 : v 8 := u3x2 h.g8.c1439 (neg2 b92) (neg2 b61)
  have b12 : v 12 := u5x3 (d2308 v h) (neg2 b61) (neg2 b5) (neg2 b7) (neg2 b92)
  exact u4x4 h.g0.c206 (neg2 b8) (neg2 b12) (neg2 b32) (neg2 b34)

theorem d2375 (v : Nat → Prop) (h : Inputs v) : v 65 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 54 ∨ ¬ v 92 ∨ v 47 ∨ ¬ v 34 ∨ ¬ v 32 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : ¬ v 65 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b61 : ¬ v 61 := u6x0 (d2374 v h) (neg2 b7) (neg2 b5) (neg2 b92) (neg2 b34) (neg2 b32)
  have b89 : ¬ v 89 := u2x0 h.g7.c1412 b65
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b53 : ¬ v 53 := u7x0 (d2373 v h) b65 (neg2 b7) (neg2 b5) b54 (neg2 b34) (neg2 b32)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b79 : ¬ v 79 := u5x0 (d1617 v h) b54 (neg2 b88) b61 (neg2 b5)
  have b78 : v 78 := u3x0 h.g8.c1448 b79 b80
  have b50 : v 50 := u2x1 (d1878 v h) (neg2 b78)
  have b51 : v 51 := u2x1 (d1884 v h) (neg2 b78)
  have b75 : ¬ v 75 := u2x0 (d2300 v h) (neg2 b78)
  have b52 : ¬ v 52 := u3x1 (d1796 v h) (neg2 b5) (neg2 b51)
  have b55 : v 55 := u4x2 h.g7.c1315 b52 b54 b65
  have b44 : ¬ v 44 := u6x0 (d1523 v h) b63 (neg2 b55) b65 (neg2 b5) (neg2 b51)
  have b59 : v 59 := u4x2 h.g6.c1174 b44 b47 b61
  have b76 : ¬ v 76 := u4x2 h.g6.c1177 b44 b47 b61
  have b48 : v 48 := u4x2 h.g6.c1180 b44 b47 b61
  have b60 : ¬ v 60 := u5x0 (d2279 v h) (neg2 b59) (neg2 b88) (neg2 b50) (neg2 b51)
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b43 : ¬ v 43 := u4x0 h.g3.c572 (neg2 b48) (neg2 b50) (neg2 b55)
  exact u4x4 h.g6.c1148 b43 b47 b60 (neg2 b77)

theorem d2376 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ ¬ v 7 ∨ ¬ v 92 ∨ ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 32 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b20 : ¬ v 20 := u4x1 h.g1.c311 (neg2 b18) (neg2 b32) (neg2 b34)
  have b19 : ¬ v 19 := u4x1 h.g1.c310 (neg2 b18) (neg2 b32) (neg2 b33)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  exact u4x4 h.g4.c803 b16 b19 b20 (neg2 b65)

theorem d2378 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ v 47 ∨ v 61 ∨ ¬ v 92 ∨ ¬ v 7 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b46 : ¬ v 46 := u4x3 h.g0.c117 (neg2 b5) (neg2 b7) (neg2 b45)
  have b44 : ¬ v 44 := u3x0 (d1790 v h) (neg2 b5) (neg2 b45)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b76 : ¬ v 76 := u4x2 h.g6.c1177 b44 b47 b61
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d2379 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 65 ∨ ¬ v 92 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 54 ∨ ¬ v 34 ∨ ¬ v 32 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b53 : ¬ v 53 := u7x0 (d2373 v h) b65 (neg2 b7) (neg2 b5) b54 (neg2 b34) (neg2 b32)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b61 : ¬ v 61 := u6x0 (d2374 v h) (neg2 b7) (neg2 b5) (neg2 b92) (neg2 b34) (neg2 b32)
  have b63 : v 63 := u9x1 (d2375 v h) b65 (neg2 b7) (neg2 b5) b54 (neg2 b92) b47 (neg2 b34) (neg2 b32)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b45 : ¬ v 45 := u6x0 (d2378 v h) b47 b61 (neg2 b92) (neg2 b7) (neg2 b5)
  have b64 : v 64 := u4x2 h.g6.c1201 b45 b47 b65
  have b50 : ¬ v 50 := u6x5 (d1950 v h) (neg2 b64) b18 b53 (neg2 b63) b90
  have b21 : v 21 := u4x3 h.g4.c810 b18 b66 (neg2 b64)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b56 : v 56 := u4x3 h.g7.c1341 b53 b54 (neg2 b79)
  have b51 : v 51 := u4x0 h.g7.c1285 b54 (neg2 b79) b61
  exact u4x4 h.g1.c368 (neg2 b16) (neg2 b21) (neg2 b51) (neg2 b56)

theorem d2380 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 80 ∨ v 89 ∨ v 61 ∨ ¬ v 5 ∨ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b63 : ¬ v 63 := u2x0 (d1929 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b79 : ¬ v 79 := u5x0 (d1617 v h) b54 (neg2 b88) b61 (neg2 b5)
  have b78 : v 78 := u3x0 h.g8.c1448 b79 b80
  have b50 : v 50 := u2x1 (d1878 v h) (neg2 b78)
  have b51 : v 51 := u2x1 (d1884 v h) (neg2 b78)
  exact u3x3 (d2269 v h) (neg2 b66) (neg2 b50) (neg2 b51)

theorem d2381 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 59 ∨ v 70 ∨ v 33 ∨ v 80 ∨ v 61 ∨ ¬ v 5 ∨ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b79 : ¬ v 79 := u5x0 (d1617 v h) b54 (neg2 b88) b61 (neg2 b5)
  have b78 : v 78 := u3x0 h.g8.c1448 b79 b80
  have b50 : v 50 := u2x1 (d1878 v h) (neg2 b78)
  have b51 : v 51 := u2x1 (d1884 v h) (neg2 b78)
  have b29 : ¬ v 29 := u2x1 (d1989 v h) (neg2 b50)
  have b60 : ¬ v 60 := u5x0 (d2279 v h) (neg2 b59) (neg2 b88) (neg2 b50) (neg2 b51)
  exact u4x4 (d1680 v h) b29 b33 b70 b60

theorem d2382 (v : Nat → Prop) (h : Inputs v) : v 65 ∨ ¬ v 92 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 54 ∨ ¬ v 34 ∨ ¬ v 32 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : ¬ v 65 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b61 : ¬ v 61 := u6x0 (d2374 v h) (neg2 b7) (neg2 b5) (neg2 b92) (neg2 b34) (neg2 b32)
  have b31 : ¬ v 31 := u4x2 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b32)
  have b30 : ¬ v 30 := u3x2 (d1779 v h) (neg2 b7) (neg2 b32)
  have b89 : ¬ v 89 := u2x0 h.g7.c1412 b65
  have b53 : ¬ v 53 := u7x0 (d2373 v h) b65 (neg2 b7) (neg2 b5) b54 (neg2 b34) (neg2 b32)
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b47 : v 47 := u8x0 (d2379 v h) b65 (neg2 b92) (neg2 b7) (neg2 b5) b54 (neg2 b34) (neg2 b32)
  have b66 : ¬ v 66 := u6x0 (d2380 v h) b80 b89 b61 (neg2 b5) b54
  have b33 : ¬ v 33 := u5x1 (d2372 v h) (neg2 b47) (neg2 b34) (neg2 b32) b66
  have b70 : ¬ v 70 := u4x2 h.g5.c961 b30 b33 b61
  have b59 : v 59 := u4x2 h.g5.c958 b30 b33 b61
  have b6 : v 6 := u6x4 (d1903 v h) b30 b70 b61 b31 b33
  have b64 : v 64 := u4x2 h.g5.c985 b31 b33 b65
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b14 : v 14 := u3x1 (d1869 v h) (neg2 b59) b8
  have b88 : ¬ v 88 := u8x0 (d2381 v h) (neg2 b59) b70 b33 b80 b61 (neg2 b5) b54
  have b87 : v 87 := u3x0 h.g7.c1395 b88 b89
  have b63 : v 63 := u2x1 h.g7.c1396 (neg2 b87)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b21 : ¬ v 21 := u3x0 (d1806 v h) (neg2 b14) (neg2 b15)
  have b18 : ¬ v 18 := u3x2 (d1767 v h) (neg2 b7) (neg2 b16)
  exact u4x4 h.g4.c810 b18 b66 (neg2 b64) b21

theorem d2383 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 54 ∨ ¬ v 34 ∨ ¬ v 32 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b30 : ¬ v 30 := u3x2 (d1779 v h) (neg2 b7) (neg2 b32)
  have b69 : ¬ v 69 := u2x0 (d1881 v h) b30
  have b31 : ¬ v 31 := u4x2 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b32)
  have b61 : ¬ v 61 := u6x0 (d2374 v h) (neg2 b7) (neg2 b5) (neg2 b92) (neg2 b34) (neg2 b32)
  have b65 : v 65 := u7x0 (d2382 v h) (neg2 b92) (neg2 b7) (neg2 b5) b54 (neg2 b34) (neg2 b32)
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b33 : ¬ v 33 := u6x3 (d2376 v h) (neg2 b65) (neg2 b7) (neg2 b92) (neg2 b34) (neg2 b32)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b70 : ¬ v 70 := u4x2 h.g5.c961 b30 b33 b61
  have b59 : v 59 := u4x2 h.g5.c958 b30 b33 b61
  have b63 : ¬ v 63 := u2x0 (d1879 v h) b16
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u3x0 h.g7.c1416 (neg2 b71) b31
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b80 : v 80 := u8x4 (d2381 v h) (neg2 b88) (neg2 b59) b70 b33 b61 (neg2 b5) b54
  have b53 : v 53 := u3x2 h.g8.c1444 (neg2 b92) (neg2 b80)
  have b52 : ¬ v 52 := u4x2 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b53)
  have b55 : ¬ v 55 := u4x3 h.g3.c521 (neg2 b32) (neg2 b34) (neg2 b53)
  exact u4x4 h.g7.c1316 b52 b54 b55 (neg2 b80)

theorem d2385 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 61 ∨ v 92 ∨ v 31 ∨ v 30 ∨ ¬ v 7 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : ¬ v 70 := u4x2 h.g5.c961 b30 b33 b61
  have b59 : v 59 := u4x2 h.g5.c958 b30 b33 b61
  have b6 : v 6 := u6x4 (d1903 v h) b30 b70 b61 b31 b33
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b90 : ¬ v 90 := u2x0 (d1888 v h) b8
  have b91 : ¬ v 91 := u3x0 h.g8.c1431 (neg2 b59) b8
  exact u3x3 h.g7.c1420 b90 b91 b92

theorem d2396 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 42 ∨ v 66 ∨ v 72 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b73 : ¬ v 73 := u4x2 h.g6.c1107 b39 b66 b42
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d2397 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 40 ∨ ¬ v 89 ∨ ¬ v 5 ∨ v 72 ∨ ¬ v 7 ∨ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b37 : ¬ v 37 := u3x0 (d1785 v h) (neg2 b39) (neg2 b7)
  have b38 : ¬ v 38 := u4x2 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b39)
  have b73 : ¬ v 73 := u4x2 h.g5.c1069 b37 b40 b61
  have b74 : ¬ v 74 := u3x1 h.g7.c1417 (neg2 b89) b38
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d2398 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 89 ∨ ¬ v 30 ∨ ¬ v 35 ∨ ¬ v 5 ∨ v 66 ∨ v 72 ∨ ¬ v 92 ∨ ¬ v 7 ∨ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b39 : ¬ v 39 := u7x0 (d2397 v h) b40 (neg2 b89) (neg2 b5) b72 (neg2 b7) b61
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b42 : v 42 := u5x1 (d2396 v h) b39 b66 b72 (neg2 b92)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b37 : ¬ v 37 := u4x2 h.g2.c473 (neg2 b30) (neg2 b35) (neg2 b42)
  exact u4x4 h.g5.c1069 b37 b40 (neg2 b73) b61

theorem d2399 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 61 ∨ ¬ v 89 ∨ ¬ v 5 ∨ v 40 ∨ ¬ v 49 ∨ ¬ v 47 ∨ ¬ v 7 ∨ ¬ v 78 ∨ v 66 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b50 : v 50 := u2x1 (d1878 v h) (neg2 b78)
  have b29 : ¬ v 29 := u2x1 (d1989 v h) (neg2 b50)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b72 : ¬ v 72 := u2x1 (d1616 v h) (neg2 b78)
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b35 : v 35 := u4x3 h.g5.c999 b32 b66 (neg2 b70)
  have b33 : ¬ v 33 := u4x0 h.g2.c503 (neg2 b35) (neg2 b47) (neg2 b49)
  have b30 : ¬ v 30 := u10x2 (d2398 v h) b40 (neg2 b89) (neg2 b35) (neg2 b5) b66 b72 (neg2 b92) (neg2 b7) b61
  exact u4x4 h.g5.c961 b30 b33 (neg2 b70) b61

theorem d2401 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 49 ∨ v 47 ∨ v 11 ∨ v 12 ∨ v 36 ∨ ¬ v 7 ∨ v 87 ∨ ¬ v 73 ∨ v 75 ∨ ¬ v 42 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b62 : v 62 := u4x3 h.g5.c1042 b36 b40 (neg2 b73)
  have b5 : v 5 := u3x1 (d1844 v h) (neg2 b62) b11
  have b61 : ¬ v 61 := u5x0 (d2308 v h) (neg2 b5) (neg2 b7) b12 (neg2 b92)
  have b45 : ¬ v 45 := u6x0 (d2378 v h) b47 b61 (neg2 b92) (neg2 b7) (neg2 b5)
  have b37 : v 37 := u4x0 h.g5.c1069 b40 (neg2 b73) b61
  have b44 : ¬ v 44 := u4x2 h.g3.c536 (neg2 b37) (neg2 b42) (neg2 b49)
  have b38 : ¬ v 38 := u3x1 (d1784 v h) (neg2 b37) (neg2 b5)
  have b76 : ¬ v 76 := u4x2 h.g6.c1177 b44 b47 b61
  have b88 : ¬ v 88 := u3x0 h.g7.c1409 (neg2 b73) b38
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  exact u3x3 h.g7.c1418 (neg2 b89) (neg2 b77) b45

theorem d2402 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 44 ∨ v 61 ∨ ¬ v 42 ∨ ¬ v 40 ∨ ¬ v 49 ∨ ¬ v 19 ∨ ¬ v 18 ∨ v 69 ∨ v 66 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b71 : ¬ v 71 := u3x1 h.g8.c1441 (neg2 b92) b32
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b35 : v 35 := u4x3 h.g5.c999 b32 b66 (neg2 b70)
  have b33 : ¬ v 33 := u7x0 (d1638 v h) (neg2 b70) (neg2 b40) (neg2 b42) (neg2 b19) (neg2 b18) b66
  have b30 : ¬ v 30 := u4x0 h.g2.c494 (neg2 b35) (neg2 b44) (neg2 b49)
  exact u4x4 h.g5.c961 b30 b33 (neg2 b70) b61

theorem d2404 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 43 ∨ ¬ v 49 ∨ v 47 ∨ v 11 ∨ ¬ v 7 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b13 : v 13 := u3x2 (d1845 v h) b5 b11
  have b62 : ¬ v 62 := u3x0 (d1844 v h) b5 b11
  have b46 : ¬ v 46 := u4x2 h.g0.c123 (neg2 b7) (neg2 b13) (neg2 b49)
  have b77 : v 77 := u4x2 (d1645 v h) b43 b47 b62
  exact u3x3 h.g8.c1443 (neg2 b92) (neg2 b77) b46

theorem d2407 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 36 ∨ ¬ v 42 ∨ v 40 ∨ v 43 ∨ ¬ v 49 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b48 : v 48 := u4x2 h.g6.c1153 b43 b47 b62
  have b41 : v 41 := u4x2 h.g5.c1045 b36 b40 b62
  exact u4x4 h.g3.c546 (neg2 b41) (neg2 b42) (neg2 b48) (neg2 b49)

theorem d2408 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 87 ∨ ¬ v 42 ∨ v 61 ∨ v 40 ∨ ¬ v 49 ∨ v 47 ∨ ¬ v 14 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b43 : ¬ v 43 := u3x0 (d1830 v h) (neg2 b49) (neg2 b14)
  have b36 : ¬ v 36 := u3x0 (d1824 v h) (neg2 b42) (neg2 b14)
  have b62 : v 62 := u7x0 (d2407 v h) b36 (neg2 b42) b40 b43 (neg2 b49) b47
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b72 : ¬ v 72 := u2x0 (d1876 v h) b36
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b41 : ¬ v 41 := u4x0 h.g3.c546 (neg2 b42) (neg2 b48) (neg2 b49)
  have b12 : ¬ v 12 := u4x0 h.g1.c252 (neg2 b14) (neg2 b48) (neg2 b49)
  have b37 : v 37 := u4x0 h.g5.c1072 b40 b41 b61
  have b74 : ¬ v 74 := u4x3 h.g5.c1046 b36 b40 b41
  have b44 : ¬ v 44 := u4x2 h.g3.c536 (neg2 b37) (neg2 b42) (neg2 b49)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b76 : ¬ v 76 := u4x2 h.g6.c1177 b44 b47 b61
  have b11 : v 11 := u12x3 (d2401 v h) b40 (neg2 b49) b47 b12 b36 (neg2 b7) b87 (neg2 b73) b75 (neg2 b42) (neg2 b92)
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b46 : ¬ v 46 := u4x2 h.g0.c122 (neg2 b7) (neg2 b11) (neg2 b48)
  exact u3x3 h.g8.c1443 (neg2 b92) (neg2 b77) b46

theorem d2409 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 61 ∨ v 40 ∨ ¬ v 49 ∨ v 47 ∨ ¬ v 14 ∨ ¬ v 19 ∨ ¬ v 18 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b43 : ¬ v 43 := u3x0 (d1830 v h) (neg2 b49) (neg2 b14)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b36 : ¬ v 36 := u3x0 (d1824 v h) (neg2 b42) (neg2 b14)
  have b72 : ¬ v 72 := u2x0 (d1876 v h) b36
  have b62 : v 62 := u7x0 (d2407 v h) b36 (neg2 b42) b40 b43 (neg2 b49) b47
  have b7 : v 7 := u3x2 h.g8.c1438 (neg2 b92) (neg2 b62)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b63 : ¬ v 63 := u2x0 (d1879 v h) b16
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b48 : ¬ v 48 := u9x0 (d2408 v h) b87 (neg2 b42) b61 b40 (neg2 b49) b47 (neg2 b14) (neg2 b92)
  have b77 : ¬ v 77 := u4x3 h.g6.c1154 b43 b47 b48
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b37 : ¬ v 37 := u4x0 h.g3.c536 (neg2 b42) (neg2 b44) (neg2 b49)
  have b73 : ¬ v 73 := u4x2 h.g5.c1069 b37 b40 b61
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b39 : v 39 := u3x2 h.g8.c1442 (neg2 b92) (neg2 b74)
  have b11 : ¬ v 11 := u6x1 (d1546 v h) (neg2 b74) (neg2 b19) (neg2 b18) (neg2 b7) (neg2 b92)
  have b5 : v 5 := u7x0 (d2404 v h) b43 (neg2 b49) b47 b11 (neg2 b7) (neg2 b92)
  have b45 : ¬ v 45 := u6x0 (d2378 v h) b47 b61 (neg2 b92) (neg2 b7) (neg2 b5)
  have b89 : ¬ v 89 := u7x2 (d2397 v h) (neg2 b39) b40 (neg2 b5) b72 (neg2 b7) b61
  have b88 : ¬ v 88 := u3x0 h.g7.c1410 (neg2 b76) b45
  exact u3x3 h.g7.c1395 b87 b88 b89

theorem d2410 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 76 ∨ v 48 ∨ v 89 ∨ ¬ v 7 ∨ v 47 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b65 : v 65 := u4x3 h.g6.c1207 b45 b47 b48
  have b88 : ¬ v 88 := u3x0 h.g7.c1410 (neg2 b76) b45
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b87 : v 87 := u3x0 h.g7.c1395 b88 b89
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b63 : v 63 := u2x1 h.g7.c1396 (neg2 b87)
  exact u2x2 (d1879 v h) (neg2 b63) b16

theorem d2412 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 45 ∨ v 89 ∨ ¬ v 7 ∨ v 43 ∨ v 47 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b77 : ¬ v 77 := u4x3 h.g6.c1154 b43 b47 b48
  have b76 : ¬ v 76 := u7x1 (d2410 v h) b45 b48 b89 (neg2 b7) b47 (neg2 b92)
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d2414 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 89 ∨ ¬ v 76 ∨ ¬ v 7 ∨ v 47 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b65 : v 65 := u4x3 h.g6.c1204 b45 b47 (neg2 b76)
  have b88 : ¬ v 88 := u3x0 h.g7.c1410 (neg2 b76) b45
  have b18 : v 18 := u3x2 h.g8.c1440 (neg2 b92) (neg2 b65)
  have b87 : v 87 := u3x0 h.g7.c1395 b88 b89
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b63 : v 63 := u2x1 h.g7.c1396 (neg2 b87)
  exact u2x2 (d1879 v h) (neg2 b63) b16

theorem d2415 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ v 56 ∨ v 78 ∨ v 66 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b79 : ¬ v 79 := u4x2 h.g7.c1323 b53 b66 b56
  exact u3x3 h.g8.c1448 b78 b79 b80

theorem d2416 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 40 ∨ ¬ v 39 ∨ v 65 ∨ ¬ v 12 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b52 : ¬ v 52 := u4x2 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b53)
  have b55 : ¬ v 55 := u4x3 h.g1.c269 (neg2 b8) (neg2 b12) (neg2 b53)
  have b54 : ¬ v 54 := u4x3 h.g3.c562 (neg2 b39) (neg2 b40) (neg2 b53)
  exact u4x4 h.g7.c1315 b52 b54 b55 b65

theorem d2417 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ v 78 ∨ v 66 ∨ ¬ v 88 ∨ ¬ v 49 ∨ ¬ v 45 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b80 : ¬ v 80 := u3x1 h.g8.c1444 (neg2 b92) b53
  have b56 : v 56 := u5x1 (d2415 v h) b53 b78 b66 (neg2 b92)
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b52 : ¬ v 52 := u4x2 h.g3.c582 (neg2 b45) (neg2 b49) (neg2 b56)
  exact u3x3 h.g7.c1411 (neg2 b88) (neg2 b79) b52

theorem d2423 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 40 ∨ ¬ v 21 ∨ v 72 ∨ ¬ v 16 ∨ ¬ v 88 ∨ v 59 ∨ ¬ v 49 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b37 : ¬ v 37 := u4x2 h.g1.c326 (neg2 b16) (neg2 b21) (neg2 b42)
  have b73 : ¬ v 73 := u5x1 (d1566 v h) (neg2 b88) (neg2 b76) (neg2 b42) (neg2 b49)
  have b74 : ¬ v 74 := u4x3 h.g5.c1067 b37 b40 b59
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d2424 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 21 ∨ v 72 ∨ ¬ v 16 ∨ ¬ v 88 ∨ v 59 ∨ ¬ v 49 ∨ ¬ v 76 ∨ v 66 ∨ ¬ v 7 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b42 : ¬ v 42 := u9x0 (d2423 v h) b40 (neg2 b21) b72 (neg2 b16) (neg2 b88) b59 (neg2 b49) (neg2 b76)
  have b37 : v 37 := u4x0 h.g5.c1068 b40 b59 b42
  have b39 : v 39 := u5x0 (d2396 v h) b42 b66 b72 (neg2 b92)
  exact u3x3 (d1785 v h) (neg2 b37) (neg2 b39) (neg2 b7)

theorem d2425 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 53 ∨ v 6 ∨ ¬ v 12 ∨ ¬ v 45 ∨ v 66 ∨ ¬ v 5 ∨ v 65 ∨ ¬ v 7 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b52 : ¬ v 52 := u4x2 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b53)
  have b89 : ¬ v 89 := u2x0 h.g7.c1412 b65
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u3x1 (d1855 v h) b65 b6
  have b59 : ¬ v 59 := u3x1 (d1858 v h) b65 b6
  have b46 : ¬ v 46 := u4x3 h.g0.c117 (neg2 b5) (neg2 b7) (neg2 b45)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b44 : ¬ v 44 := u3x0 (d1790 v h) (neg2 b5) (neg2 b45)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b49 : v 49 := u4x3 h.g6.c1215 b46 b66 (neg2 b76)
  have b63 : v 63 := u6x1 (d1487 v h) b65 b6 (neg2 b8) b52 (neg2 b53)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b72 : ¬ v 72 := u3x0 (d1605 v h) (neg2 b15) (neg2 b16)
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b21 : v 21 := u4x3 h.g4.c810 b18 b66 (neg2 b64)
  have b40 : v 40 := u11x0 (d2424 v h) (neg2 b21) b72 (neg2 b16) (neg2 b88) b59 (neg2 b49) (neg2 b76) b66 (neg2 b7) (neg2 b92)
  have b39 : ¬ v 39 := u8x2 (d2416 v h) (neg2 b53) (neg2 b40) b65 (neg2 b12) (neg2 b8) (neg2 b5) (neg2 b7)
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b42 : v 42 := u5x1 (d2396 v h) b39 b66 b72 (neg2 b92)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  exact u5x5 (d1566 v h) (neg2 b88) (neg2 b73) (neg2 b76) (neg2 b42) (neg2 b49)

theorem d2426 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 21 ∨ ¬ v 16 ∨ v 61 ∨ v 59 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b44 : ¬ v 44 := u4x2 h.g1.c347 (neg2 b16) (neg2 b21) (neg2 b49)
  have b47 : v 47 := u4x1 h.g6.c1174 b44 b59 b61
  have b37 : ¬ v 37 := u4x2 h.g1.c326 (neg2 b16) (neg2 b21) (neg2 b42)
  have b40 : ¬ v 40 := u4x0 h.g3.c545 (neg2 b42) (neg2 b47) (neg2 b49)
  exact u4x4 h.g5.c1066 b37 b40 b59 b61

theorem d2428 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 42 ∨ ¬ v 12 ∨ v 66 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b72 : v 72 := u5x3 (d2396 v h) b39 b42 b66 (neg2 b92)
  have b41 : v 41 := u4x2 h.g6.c1110 b39 b66 b42
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  exact u3x3 (d1823 v h) (neg2 b41) (neg2 b12) (neg2 b36)

theorem d2433 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ v 18 ∨ ¬ v 63 ∨ ¬ v 88 ∨ ¬ v 49 ∨ ¬ v 45 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b66 : ¬ v 66 := u2x1 (d1929 v h) (neg2 b63)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b50 : ¬ v 50 := u6x5 (d1950 v h) (neg2 b64) b18 b53 (neg2 b63) b90
  have b78 : v 78 := u7x1 (d2417 v h) b53 b66 (neg2 b88) (neg2 b49) (neg2 b45) (neg2 b92)
  exact u2x2 (d1878 v h) (neg2 b78) b50

theorem d2436 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 75 ∨ v 65 ∨ ¬ v 53 ∨ v 63 ∨ ¬ v 8 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : v 5 := u7x2 (d1541 v h) b65 b63 (neg2 b7) (neg2 b8) b75 (neg2 b92)
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b52 : ¬ v 52 := u4x2 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b53)
  exact u6x6 (d1487 v h) b65 b63 b6 (neg2 b8) b52 (neg2 b53)

theorem d2438 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 62 ∨ v 7 ∨ v 43 ∨ v 65 ∨ ¬ v 53 ∨ v 66 ∨ v 63 ∨ ¬ v 8 ∨ ¬ v 45 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b50 : ¬ v 50 := u3x2 (d1833 v h) (neg2 b8) (neg2 b53)
  have b67 : v 67 := u3x1 (d1848 v h) b13 b7
  have b60 : ¬ v 60 := u4x2 h.g3.c648 b7 b66 b13
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b47 : v 47 := u4x1 h.g6.c1147 b43 b60 b62
  have b6 : ¬ v 6 := u6x3 (d1551 v h) (neg2 b24) (neg2 b47) (neg2 b45) b60 (neg2 b68)
  have b52 : ¬ v 52 := u4x2 h.g3.c580 (neg2 b45) (neg2 b47) (neg2 b54)
  exact u6x6 (d1487 v h) b65 b63 b6 (neg2 b8) b52 (neg2 b53)

theorem d2440 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 55 ∨ v 67 ∨ ¬ v 6 ∨ ¬ v 54 ∨ v 60 ∨ v 66 ∨ v 63 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b41 : v 41 := u6x1 (d1725 v h) b42 (neg2 b8) (neg2 b6) b63 b66
  have b40 : v 40 := u6x1 (d1552 v h) b42 b67 b66 (neg2 b8) b60
  exact u4x4 h.g3.c565 (neg2 b40) (neg2 b41) (neg2 b54) (neg2 b55)

theorem d2441 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 65 ∨ ¬ v 53 ∨ v 66 ∨ v 63 ∨ ¬ v 8 ∨ ¬ v 49 ∨ ¬ v 45 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b50 : ¬ v 50 := u3x2 (d1833 v h) (neg2 b8) (neg2 b53)
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b7 : ¬ v 7 := u7x0 (d2436 v h) b75 b65 (neg2 b53) b63 (neg2 b8) (neg2 b92)
  have b62 : ¬ v 62 := u3x1 h.g8.c1438 (neg2 b92) b7
  have b13 : v 13 := u11x0 (d2438 v h) b62 b7 b43 b65 (neg2 b53) b66 b63 (neg2 b8) (neg2 b45) (neg2 b68)
  have b5 : ¬ v 5 := u4x0 h.g0.c120 (neg2 b13) (neg2 b45) (neg2 b49)
  have b11 : v 11 := u3x1 (d1843 v h) b5 b65
  have b60 : ¬ v 60 := u3x1 (d1840 v h) b5 b65
  have b47 : v 47 := u4x1 h.g6.c1147 b43 b60 b62
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  have b56 : ¬ v 56 := u4x3 h.g3.c587 (neg2 b47) (neg2 b49) (neg2 b54)
  have b52 : ¬ v 52 := u4x2 h.g3.c580 (neg2 b45) (neg2 b47) (neg2 b54)
  have b6 : v 6 := u6x2 (d1487 v h) b65 b63 (neg2 b8) b52 (neg2 b53)
  have b24 : ¬ v 24 := u6x0 (d1551 v h) (neg2 b47) (neg2 b45) (neg2 b6) b60 (neg2 b68)
  have b67 : ¬ v 67 := u4x2 h.g4.c889 b24 b63 b65
  have b55 : v 55 := u4x2 h.g7.c1299 b52 b63 b56
  have b42 : v 42 := u9x0 (d2440 v h) (neg2 b55) b67 (neg2 b6) (neg2 b54) b60 b66 b63 (neg2 b8)
  have b38 : ¬ v 38 := u4x0 h.g3.c540 (neg2 b42) (neg2 b45) (neg2 b49)
  have b40 : ¬ v 40 := u4x0 h.g3.c545 (neg2 b42) (neg2 b47) (neg2 b49)
  have b41 : ¬ v 41 := u4x2 h.g0.c105 (neg2 b11) (neg2 b13) (neg2 b42)
  exact u4x4 h.g6.c1099 b38 b40 b41 b65

theorem d2442 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 60 ∨ ¬ v 19 ∨ v 62 ∨ ¬ v 43 ∨ ¬ v 21 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b40 : ¬ v 40 := u4x2 h.g1.c335 (neg2 b19) (neg2 b21) (neg2 b42)
  have b36 : ¬ v 36 := u4x0 h.g3.c531 (neg2 b42) (neg2 b43) (neg2 b49)
  exact u4x4 h.g5.c1039 b36 b40 b60 b62

theorem d2443 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 67 ∨ ¬ v 19 ∨ v 62 ∨ ¬ v 54 ∨ ¬ v 43 ∨ ¬ v 21 ∨ ¬ v 53 ∨ v 66 ∨ ¬ v 8 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b42 : ¬ v 42 := u7x0 (d2442 v h) b60 (neg2 b19) b62 (neg2 b43) (neg2 b21) (neg2 b49)
  have b39 : v 39 := u4x0 h.g6.c1104 b66 b67 b42
  have b40 : v 40 := u6x1 (d1552 v h) b42 b67 b66 (neg2 b8) b60
  exact u4x4 h.g3.c562 (neg2 b39) (neg2 b40) (neg2 b53) (neg2 b54)

theorem d2444 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ ¬ v 19 ∨ v 62 ∨ ¬ v 52 ∨ ¬ v 43 ∨ ¬ v 21 ∨ v 65 ∨ ¬ v 53 ∨ v 66 ∨ ¬ v 8 ∨ ¬ v 49 ∨ ¬ v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b12 : v 12 := u3x0 (d1861 v h) b65 b6
  have b55 : ¬ v 55 := u4x3 h.g1.c269 (neg2 b8) (neg2 b12) (neg2 b53)
  have b50 : ¬ v 50 := u3x2 (d1833 v h) (neg2 b8) (neg2 b53)
  have b56 : ¬ v 56 := u4x3 h.g3.c582 (neg2 b45) (neg2 b49) (neg2 b52)
  have b54 : v 54 := u4x1 h.g6.c1263 b50 b55 b56
  have b60 : v 60 := u11x0 (d2443 v h) b67 (neg2 b19) b62 (neg2 b54) (neg2 b43) (neg2 b21) (neg2 b53) b66 (neg2 b8) (neg2 b49)
  have b5 : v 5 := u3x0 (d1840 v h) (neg2 b60) b65
  have b13 : ¬ v 13 := u4x1 h.g0.c120 (neg2 b5) (neg2 b45) (neg2 b49)
  have b7 : ¬ v 7 := u4x1 h.g0.c138 (neg2 b5) (neg2 b52) (neg2 b53)
  exact u3x3 (d1848 v h) b13 b67 b7

theorem d2445 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 54 ∨ ¬ v 52 ∨ ¬ v 43 ∨ v 63 ∨ ¬ v 49 ∨ ¬ v 45 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b28 : ¬ v 28 := u4x1 h.g2.c435 (neg2 b24) (neg2 b45) (neg2 b49)
  have b22 : ¬ v 22 := u4x0 h.g2.c422 (neg2 b24) (neg2 b43) (neg2 b45)
  have b26 : ¬ v 26 := u4x1 h.g2.c454 (neg2 b24) (neg2 b52) (neg2 b54)
  exact u4x4 h.g4.c855 b22 b26 (neg2 b67) b28

theorem d2446 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 67 ∨ ¬ v 52 ∨ ¬ v 43 ∨ ¬ v 49 ∨ ¬ v 45 ∨ ¬ v 64 ∨ v 65 ∨ v 66 ∨ ¬ v 53 ∨ ¬ v 8 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b15 : ¬ v 15 := u4x0 h.g1.c342 (neg2 b21) (neg2 b43) (neg2 b49)
  have b19 : ¬ v 19 := u12x1 (d2444 v h) b67 b62 (neg2 b52) (neg2 b43) (neg2 b21) b65 (neg2 b53) b66 (neg2 b8) (neg2 b49) (neg2 b45)
  exact u4x4 h.g4.c772 b15 b19 (neg2 b64) b62

theorem d2447 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 45 ∨ ¬ v 92 ∨ v 65 ∨ v 66 ∨ ¬ v 53 ∨ ¬ v 8 ∨ v 62 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 h.g7.c1412 b65
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b50 : ¬ v 50 := u3x2 (d1833 v h) (neg2 b8) (neg2 b53)
  have b43 : v 43 := u9x0 (d2441 v h) b65 (neg2 b53) b66 b63 (neg2 b8) (neg2 b49) (neg2 b45) (neg2 b92)
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b12 : v 12 := u3x0 (d1861 v h) b65 b6
  have b52 : v 52 := u6x4 (d1487 v h) b65 b63 b6 (neg2 b8) (neg2 b53)
  have b55 : ¬ v 55 := u4x3 h.g1.c269 (neg2 b8) (neg2 b12) (neg2 b53)
  have b54 : v 54 := u4x1 h.g6.c1261 b50 b55 b62
  have b67 : ¬ v 67 := u8x0 (d2445 v h) (neg2 b54) (neg2 b52) (neg2 b43) b63 (neg2 b49) (neg2 b45) (neg2 b68)
  have b21 : ¬ v 21 := u12x0 (d2446 v h) b67 (neg2 b52) (neg2 b43) (neg2 b49) (neg2 b45) (neg2 b64) b65 b66 (neg2 b53) (neg2 b8) b62
  have b18 : v 18 := u4x0 h.g4.c810 b66 (neg2 b64) b21
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b20 : ¬ v 20 := u4x3 h.g0.c164 (neg2 b8) (neg2 b12) (neg2 b18)
  have b19 : ¬ v 19 := u4x1 h.g1.c373 (neg2 b18) (neg2 b53) (neg2 b54)
  exact u4x4 h.g4.c777 b15 b19 b20 b21

theorem d2450 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 49 ∨ ¬ v 45 ∨ ¬ v 92 ∨ v 66 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b43 : ¬ v 43 := u3x1 (d1826 v h) (neg2 b45) (neg2 b6)
  have b46 : ¬ v 46 := u4x3 h.g1.c243 (neg2 b6) (neg2 b8) (neg2 b45)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b76 : ¬ v 76 := u4x2 h.g6.c1215 b46 b66 b49
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d2451 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 92 ∨ v 63 ∨ v 65 ∨ v 66 ∨ ¬ v 53 ∨ ¬ v 8 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : ¬ v 49 := u9x0 (d2447 v h) (neg2 b45) (neg2 b92) b65 b66 (neg2 b53) (neg2 b8) b62 b63
  have b6 : ¬ v 6 := u6x0 (d2450 v h) b49 (neg2 b45) (neg2 b92) b66 (neg2 b8)
  have b12 : v 12 := u3x0 (d1861 v h) b65 b6
  have b52 : v 52 := u6x4 (d1487 v h) b65 b63 b6 (neg2 b8) (neg2 b53)
  have b46 : v 46 := u5x0 (d1587 v h) b66 b49 (neg2 b12) (neg2 b92)
  exact u4x4 h.g3.c579 (neg2 b45) (neg2 b46) (neg2 b52) (neg2 b53)

theorem d2452 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 49 ∨ ¬ v 48 ∨ ¬ v 92 ∨ v 66 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b46 : v 46 := u5x0 (d1587 v h) b66 b49 (neg2 b12) (neg2 b92)
  exact u4x4 h.g1.c248 (neg2 b8) (neg2 b12) (neg2 b46) (neg2 b48)

theorem d2453 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 48 ∨ v 76 ∨ ¬ v 92 ∨ v 65 ∨ v 66 ∨ ¬ v 53 ∨ ¬ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 h.g7.c1412 b65
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b52 : ¬ v 52 := u4x2 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b53)
  have b55 : v 55 := u4x2 h.g7.c1297 b52 b63 b65
  have b46 : ¬ v 46 := u4x0 h.g3.c584 (neg2 b48) (neg2 b53) (neg2 b55)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  have b75 : v 75 := u3x0 h.g8.c1447 b76 b77
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b11 : ¬ v 11 := u3x1 (d1793 v h) (neg2 b44) (neg2 b48)
  have b5 : v 5 := u3x0 (d1843 v h) b11 b65
  have b7 : ¬ v 7 := u4x1 h.g0.c12 (neg2 b5) (neg2 b6) (neg2 b8)
  have b13 : v 13 := u3x2 (d1854 v h) b7 b11
  have b41 : v 41 := u8x0 (d2274 v h) b65 (neg2 b8) (neg2 b13) (neg2 b5) (neg2 b6) b66 b63
  have b39 : ¬ v 39 := u4x0 h.g3.c563 (neg2 b41) (neg2 b53) (neg2 b55)
  have b36 : ¬ v 36 := u4x0 h.g3.c530 (neg2 b41) (neg2 b43) (neg2 b48)
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b72 : ¬ v 72 := u2x0 (d1876 v h) b36
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b38 : ¬ v 38 := u8x0 (d2276 v h) b72 (neg2 b8) (neg2 b92) (neg2 b13) (neg2 b5) (neg2 b6) b66
  exact u3x3 h.g7.c1409 (neg2 b88) (neg2 b73) b38

theorem d2454 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 76 ∨ v 63 ∨ ¬ v 92 ∨ v 65 ∨ v 66 ∨ ¬ v 53 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : ¬ v 6 := u9x0 (d2453 v h) (neg2 b48) b76 (neg2 b92) b65 b66 (neg2 b53) (neg2 b8) b63
  have b12 : v 12 := u3x0 (d1861 v h) b65 b6
  have b43 : ¬ v 43 := u3x1 (d1829 v h) (neg2 b48) (neg2 b12)
  have b46 : ¬ v 46 := u4x2 h.g1.c248 (neg2 b8) (neg2 b12) (neg2 b48)
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  exact u3x3 h.g8.c1447 b75 b76 b77

theorem d2455 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 65 ∨ v 63 ∨ v 62 ∨ v 66 ∨ ¬ v 53 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b45 : ¬ v 45 := u8x0 (d2451 v h) (neg2 b92) b63 b65 b66 (neg2 b53) (neg2 b8) b62
  have b76 : ¬ v 76 := u4x2 h.g6.c1186 b45 b63 b65
  have b48 : v 48 := u4x2 h.g6.c1189 b45 b63 b65
  exact u8x8 (d2454 v h) (neg2 b48) b76 b63 (neg2 b92) b65 b66 (neg2 b53) (neg2 b8)

theorem d2456 (v : Nat → Prop) (h : Inputs v) : v 65 ∨ v 66 ∨ ¬ v 53 ∨ ¬ v 8 ∨ v 62 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : ¬ v 65 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 h.g7.c1412 b65
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b92 : ¬ v 92 := u7x0 (d2455 v h) b65 b63 b62 b66 (neg2 b53) (neg2 b8)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b60 : v 60 := u5x2 (d1495 v h) (neg2 b18) (neg2 b8) b62 (neg2 b53)
  have b7 : v 7 := u3x2 h.g8.c1430 (neg2 b91) (neg2 b60)
  have b5 : v 5 := u3x0 (d1840 v h) (neg2 b60) b65
  have b6 : ¬ v 6 := u5x3 (d1724 v h) (neg2 b60) (neg2 b8) (neg2 b88) (neg2 b91)
  have b52 : ¬ v 52 := u4x2 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b53)
  exact u6x6 (d1487 v h) b65 b63 b6 (neg2 b8) b52 (neg2 b53)

theorem d2457 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 52 ∨ v 6 ∨ v 62 ∨ ¬ v 53 ∨ ¬ v 91 ∨ ¬ v 65 ∨ v 90 ∨ ¬ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b50 : ¬ v 50 := u3x2 (d1833 v h) (neg2 b8) (neg2 b53)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b55 : v 55 := u5x2 (d1990 v h) b52 (neg2 b88) b63 b78
  have b18 : v 18 := u4x0 (d1911 v h) b90 (neg2 b64) (neg2 b65)
  have b12 : ¬ v 12 := u4x1 h.g1.c269 (neg2 b8) (neg2 b53) (neg2 b55)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b60 : v 60 := u5x2 (d1495 v h) (neg2 b18) (neg2 b8) b62 (neg2 b53)
  have b14 : v 14 := u3x0 (d1863 v h) b12 b6
  have b19 : v 19 := u6x0 (d2106 v h) b15 b59 (neg2 b91) (neg2 b18) (neg2 b65)
  have b7 : v 7 := u3x2 h.g8.c1430 (neg2 b91) (neg2 b60)
  have b56 : ¬ v 56 := u4x3 h.g1.c270 (neg2 b8) (neg2 b14) (neg2 b53)
  have b54 : ¬ v 54 := u4x3 h.g1.c373 (neg2 b18) (neg2 b19) (neg2 b53)
  have b51 : ¬ v 51 := u3x0 (d1797 v h) (neg2 b7) (neg2 b53)
  exact u4x4 h.g7.c1284 b51 b54 b59 b56

theorem d2458 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 6 ∨ v 62 ∨ ¬ v 53 ∨ ¬ v 91 ∨ ¬ v 65 ∨ v 90 ∨ ¬ v 8 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b50 : ¬ v 50 := u3x2 (d1833 v h) (neg2 b8) (neg2 b53)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u10x0 (d2457 v h) b52 b6 b62 (neg2 b53) (neg2 b91) (neg2 b65) b90 (neg2 b8) b63
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b56 : v 56 := u5x1 (d2004 v h) b52 (neg2 b89) b63 b78
  have b80 : ¬ v 80 := u3x1 h.g7.c1419 (neg2 b89) b52
  have b14 : ¬ v 14 := u4x1 h.g1.c270 (neg2 b8) (neg2 b53) (neg2 b56)
  have b54 : v 54 := u4x3 (d1595 v h) b50 b62 b80
  have b64 : v 64 := u3x1 (d1857 v h) b14 b6
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  have b18 : v 18 := u4x0 (d1911 v h) b90 (neg2 b64) (neg2 b65)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b19 : ¬ v 19 := u4x1 h.g1.c373 (neg2 b18) (neg2 b53) (neg2 b54)
  exact u6x6 (d2106 v h) b19 b15 b59 (neg2 b91) (neg2 b18) (neg2 b65)

theorem d2459 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 62 ∨ ¬ v 53 ∨ ¬ v 91 ∨ ¬ v 65 ∨ v 90 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b50 : ¬ v 50 := u3x2 (d1833 v h) (neg2 b8) (neg2 b53)
  have b18 : v 18 := u4x0 (d1911 v h) b90 (neg2 b64) (neg2 b65)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b60 : v 60 := u5x2 (d1495 v h) (neg2 b18) (neg2 b8) b62 (neg2 b53)
  have b19 : v 19 := u4x1 h.g4.c773 b15 (neg2 b64) (neg2 b65)
  have b7 : v 7 := u3x2 h.g8.c1430 (neg2 b91) (neg2 b60)
  have b54 : ¬ v 54 := u4x3 h.g1.c373 (neg2 b18) (neg2 b19) (neg2 b53)
  have b51 : ¬ v 51 := u3x0 (d1797 v h) (neg2 b7) (neg2 b53)
  have b80 : v 80 := u4x2 (d1595 v h) b50 b62 b54
  have b59 : ¬ v 59 := u7x2 (d1482 v h) b54 (neg2 b8) (neg2 b60) (neg2 b7) b51 (neg2 b53)
  exact u4x4 h.g6.c1283 b51 b54 b59 (neg2 b80)

theorem d2460 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 7 ∨ ¬ v 60 ∨ v 62 ∨ ¬ v 53 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b51 : ¬ v 51 := u3x0 (d1797 v h) (neg2 b7) (neg2 b53)
  have b50 : ¬ v 50 := u3x2 (d1833 v h) (neg2 b8) (neg2 b53)
  have b80 : v 80 := u4x2 (d1595 v h) b50 b62 b54
  have b59 : ¬ v 59 := u7x2 (d1482 v h) b54 (neg2 b8) (neg2 b60) (neg2 b7) b51 (neg2 b53)
  exact u4x4 h.g6.c1283 b51 b54 b59 (neg2 b80)

theorem d2461 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ v 11 ∨ ¬ v 7 ∨ v 64 ∨ ¬ v 53 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u4x0 h.g1.c264 (neg2 b8) (neg2 b52) (neg2 b53)
  have b5 : ¬ v 5 := u4x0 h.g0.c138 (neg2 b7) (neg2 b52) (neg2 b53)
  have b14 : v 14 := u3x0 (d1857 v h) b64 b6
  have b13 : v 13 := u3x2 (d1845 v h) b5 b11
  exact u4x4 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8) (neg2 b14)

theorem d2462 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 62 ∨ ¬ v 53 ∨ ¬ v 91 ∨ ¬ v 65 ∨ v 90 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b64 : ¬ v 64 := u7x0 (d2459 v h) b62 (neg2 b53) (neg2 b91) (neg2 b65) b90 (neg2 b8)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b60 : v 60 := u5x2 (d1495 v h) (neg2 b18) (neg2 b8) b62 (neg2 b53)
  have b63 : ¬ v 63 := u2x0 (d1873 v h) b15
  have b7 : v 7 := u3x2 h.g8.c1430 (neg2 b91) (neg2 b60)
  have b16 : ¬ v 16 := u3x1 (d1767 v h) (neg2 b7) (neg2 b18)
  have b54 : v 54 := u6x0 (d2460 v h) (neg2 b7) (neg2 b60) b62 (neg2 b53) (neg2 b8)
  have b19 : ¬ v 19 := u4x1 h.g1.c373 (neg2 b18) (neg2 b53) (neg2 b54)
  have b20 : v 20 := u4x2 h.g4.c803 b16 b19 (neg2 b65)
  have b11 : ¬ v 11 := u4x1 h.g0.c38 (neg2 b7) (neg2 b18) (neg2 b20)
  have b52 : ¬ v 52 := u6x0 (d2461 v h) b11 (neg2 b7) b64 (neg2 b53) (neg2 b8)
  have b6 : v 6 := u9x1 (d2458 v h) b52 b62 (neg2 b53) (neg2 b91) (neg2 b65) b90 (neg2 b8) b63
  have b56 : v 56 := u4x3 h.g7.c1293 b52 b63 b64
  have b5 : ¬ v 5 := u4x0 h.g0.c12 (neg2 b7) (neg2 b6) (neg2 b8)
  have b13 : ¬ v 13 := u4x1 h.g0.c144 (neg2 b7) (neg2 b53) (neg2 b56)
  exact u3x3 (d1845 v h) b5 b11 b13

theorem d2463 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 45 ∨ ¬ v 48 ∨ v 72 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b73 : ¬ v 73 := u3x1 h.g8.c1434 (neg2 b91) b39
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b41 : v 41 := u4x2 h.g6.c1109 b39 b66 (neg2 b74)
  have b38 : v 38 := u3x2 h.g7.c1417 (neg2 b89) (neg2 b74)
  exact u4x4 h.g3.c539 (neg2 b38) (neg2 b41) (neg2 b45) (neg2 b48)

theorem d2466 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 13 ∨ ¬ v 54 ∨ ¬ v 7 ∨ ¬ v 53 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b44 : ¬ v 44 := u3x0 (d1791 v h) (neg2 b7) (neg2 b46)
  have b47 : ¬ v 47 := u4x1 h.g3.c583 (neg2 b46) (neg2 b53) (neg2 b54)
  have b49 : ¬ v 49 := u4x3 h.g0.c123 (neg2 b7) (neg2 b13) (neg2 b46)
  exact u4x4 h.g6.c1182 b44 b47 b48 b49

theorem d2467 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 54 ∨ ¬ v 7 ∨ ¬ v 53 ∨ v 48 ∨ v 66 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b46 : ¬ v 46 := u6x0 (d2466 v h) (neg2 b13) (neg2 b54) (neg2 b7) (neg2 b53) b48
  have b49 : v 49 := u4x3 h.g6.c1218 b46 b66 b48
  have b75 : v 75 := u5x2 (d2163 v h) b46 (neg2 b91) b48 b66
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  exact u2x2 (d1883 v h) (neg2 b75) b44

theorem d2468 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 16 ∨ ¬ v 15 ∨ ¬ v 14 ∨ v 77 ∨ v 48 ∨ v 66 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u5x2 (d2163 v h) b46 (neg2 b91) b48 b66
  have b43 : ¬ v 43 := u7x0 (d1655 v h) (neg2 b14) b77 b46 (neg2 b16) b66 (neg2 b15)
  exact u2x2 (d1877 v h) (neg2 b75) b43

theorem d2469 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 7 ∨ v 62 ∨ ¬ v 53 ∨ ¬ v 8 ∨ v 77 ∨ v 48 ∨ ¬ v 65 ∨ v 66 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b64 : ¬ v 64 := u7x0 (d2459 v h) b62 (neg2 b53) (neg2 b91) (neg2 b65) b90 (neg2 b8)
  have b54 : v 54 := u6x0 (d2460 v h) (neg2 b7) (neg2 b60) b62 (neg2 b53) (neg2 b8)
  have b13 : ¬ v 13 := u7x0 (d2467 v h) (neg2 b54) (neg2 b7) (neg2 b53) b48 b66 (neg2 b91)
  have b5 : v 5 := u3x0 (d1842 v h) b13 (neg2 b60)
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b52 : ¬ v 52 := u4x2 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b53)
  have b14 : v 14 := u3x0 (d1857 v h) b64 b6
  have b63 : v 63 := u9x8 (d2458 v h) b52 b6 b62 (neg2 b53) (neg2 b91) (neg2 b65) b90 (neg2 b8)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  have b46 : v 46 := u8x0 (d2468 v h) (neg2 b16) (neg2 b15) (neg2 b14) b77 b48 b66 (neg2 b91)
  have b44 : ¬ v 44 := u3x0 (d1791 v h) (neg2 b7) (neg2 b46)
  have b47 : ¬ v 47 := u4x1 h.g3.c583 (neg2 b46) (neg2 b53) (neg2 b54)
  have b49 : ¬ v 49 := u4x3 h.g1.c249 (neg2 b8) (neg2 b14) (neg2 b46)
  exact u4x4 h.g6.c1182 b44 b47 b48 b49

theorem d2470 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 62 ∨ ¬ v 53 ∨ ¬ v 8 ∨ v 77 ∨ v 48 ∨ ¬ v 65 ∨ v 66 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b64 : ¬ v 64 := u7x0 (d2459 v h) b62 (neg2 b53) (neg2 b91) (neg2 b65) b90 (neg2 b8)
  have b50 : ¬ v 50 := u3x2 (d1833 v h) (neg2 b8) (neg2 b53)
  have b60 : ¬ v 60 := u10x0 (d2469 v h) (neg2 b7) b62 (neg2 b53) (neg2 b8) b77 b48 (neg2 b65) b66 (neg2 b91)
  have b46 : ¬ v 46 := u5x0 (d1496 v h) (neg2 b8) b60 b62 (neg2 b53)
  have b54 : v 54 := u4x1 h.g6.c1255 b50 b60 b62
  have b49 : v 49 := u4x3 h.g6.c1218 b46 b66 b48
  have b75 : v 75 := u5x2 (d2163 v h) b46 (neg2 b91) b48 b66
  have b13 : ¬ v 13 := u7x0 (d2467 v h) (neg2 b54) (neg2 b7) (neg2 b53) b48 b66 (neg2 b91)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b5 : v 5 := u3x1 (d1839 v h) b13 b64
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  exact u3x3 (d1857 v h) b14 b64 b6

theorem d2472 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 73 ∨ ¬ v 11 ∨ ¬ v 26 ∨ ¬ v 24 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : ¬ v 36 := u3x1 (d1820 v h) (neg2 b38) (neg2 b6)
  have b37 : ¬ v 37 := u3x0 (d1784 v h) (neg2 b38) (neg2 b5)
  have b41 : ¬ v 41 := u4x3 h.g0.c98 (neg2 b5) (neg2 b11) (neg2 b38)
  have b40 : ¬ v 40 := u4x3 h.g2.c412 (neg2 b24) (neg2 b26) (neg2 b38)
  have b72 : ¬ v 72 := u2x0 (d1876 v h) b36
  have b74 : ¬ v 74 := u4x3 h.g5.c1073 b37 b40 b41
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d2473 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 11 ∨ ¬ v 26 ∨ ¬ v 24 ∨ ¬ v 89 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 66 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b73 : ¬ v 73 := u3x1 h.g8.c1434 (neg2 b91) b39
  have b38 : ¬ v 38 := u7x0 (d2472 v h) b73 (neg2 b11) (neg2 b26) (neg2 b24) (neg2 b5) (neg2 b6)
  have b74 : ¬ v 74 := u3x1 h.g7.c1417 (neg2 b89) b38
  have b72 : v 72 := u3x0 h.g8.c1446 b73 b74
  have b42 : v 42 := u5x1 (d1555 v h) b39 b66 b74 (neg2 b11)
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  exact u4x4 h.g3.c531 (neg2 b36) (neg2 b42) (neg2 b43) (neg2 b49)

theorem d2474 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b15 : v 15 := u2x1 (d1873 v h) (neg2 b63)
  have b16 : v 16 := u2x1 (d1879 v h) (neg2 b63)
  exact u4x4 h.g1.c337 (neg2 b15) (neg2 b16) (neg2 b43) (neg2 b44)

theorem d2475 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 39 ∨ ¬ v 8 ∨ v 63 ∨ ¬ v 6 ∨ v 64 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b38 : ¬ v 38 := u4x2 h.g0.c222 (neg2 b6) (neg2 b8) (neg2 b39)
  have b42 : v 42 := u4x3 h.g5.c1077 b38 b63 b64
  have b52 : ¬ v 52 := u4x2 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b53)
  have b56 : v 56 := u4x3 h.g7.c1293 b52 b63 b64
  exact u4x4 h.g3.c564 (neg2 b39) (neg2 b42) (neg2 b53) (neg2 b56)

theorem d2476 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 63 ∨ ¬ v 26 ∨ ¬ v 24 ∨ ¬ v 89 ∨ v 13 ∨ v 78 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 66 ∨ v 64 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b5 : v 5 := u3x1 (d1839 v h) b13 b64
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b6 : v 6 := u3x2 (d1857 v h) b14 b64
  have b7 : ¬ v 7 := u4x1 h.g0.c12 (neg2 b5) (neg2 b6) (neg2 b8)
  have b11 : v 11 := u3x1 (d1854 v h) b7 b13
  have b39 : v 39 := u11x0 (d2473 v h) (neg2 b11) (neg2 b26) (neg2 b24) (neg2 b89) (neg2 b5) (neg2 b6) (neg2 b43) (neg2 b49) b66 (neg2 b91)
  have b53 : ¬ v 53 := u6x0 (d2475 v h) (neg2 b39) (neg2 b8) b63 (neg2 b6) b64
  have b79 : ¬ v 79 := u3x1 h.g8.c1436 (neg2 b91) b53
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b52 : v 52 := u3x2 h.g7.c1419 (neg2 b89) (neg2 b80)
  have b55 : v 55 := u4x2 h.g7.c1325 b53 b66 (neg2 b80)
  exact u4x4 h.g0.c140 (neg2 b5) (neg2 b11) (neg2 b52) (neg2 b55)

theorem d2477 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 13 ∨ v 14 ∨ ¬ v 5 ∨ v 64 ∨ ¬ v 53 ∨ ¬ v 56 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : v 6 := u3x2 (d1857 v h) b14 b64
  have b8 : ¬ v 8 := u6x2 (d2475 v h) (neg2 b53) (neg2 b39) b63 (neg2 b6) b64
  have b42 : ¬ v 42 := u4x1 h.g3.c564 (neg2 b39) (neg2 b53) (neg2 b56)
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b38 : v 38 := u4x0 h.g5.c1077 b63 b64 b42
  have b11 : ¬ v 11 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b12)
  have b7 : ¬ v 7 := u4x1 h.g0.c96 (neg2 b5) (neg2 b38) (neg2 b39)
  exact u3x3 (d1854 v h) b7 b11 b13

theorem d2478 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 12 ∨ v 39 ∨ ¬ v 6 ∨ v 64 ∨ v 63 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b38 : v 38 := u4x0 h.g5.c1077 b63 b64 b42
  have b41 : v 41 := u4x2 h.g6.c1110 b39 b66 b42
  exact u4x4 h.g0.c224 (neg2 b6) (neg2 b12) (neg2 b38) (neg2 b41)

theorem d2479 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 73 ∨ v 39 ∨ ¬ v 49 ∨ v 64 ∨ ¬ v 75 ∨ v 66 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b6 : v 6 := u3x2 (d1857 v h) b14 b64
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b42 : v 42 := u7x0 (d2478 v h) (neg2 b12) b39 (neg2 b6) b64 b63 b66
  have b36 : ¬ v 36 := u4x0 h.g3.c531 (neg2 b42) (neg2 b43) (neg2 b49)
  have b72 : ¬ v 72 := u2x0 (d1876 v h) b36
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b41 : v 41 := u4x2 h.g6.c1109 b39 b66 (neg2 b74)
  have b38 : v 38 := u3x2 h.g7.c1417 (neg2 b89) (neg2 b74)
  exact u4x4 h.g0.c224 (neg2 b6) (neg2 b12) (neg2 b38) (neg2 b41)

theorem d2480 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 64 ∨ v 52 ∨ ¬ v 75 ∨ v 66 ∨ ¬ v 89 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b80 : ¬ v 80 := u3x1 h.g7.c1419 (neg2 b89) b52
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b53 : v 53 := u3x2 h.g8.c1436 (neg2 b91) (neg2 b79)
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b56 : v 56 := u5x1 (d2004 v h) b52 (neg2 b89) b63 b78
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b45 : ¬ v 45 := u3x2 (d1790 v h) (neg2 b44) (neg2 b5)
  have b49 : v 49 := u4x3 h.g6.c1185 b45 b63 b64
  have b46 : ¬ v 46 := u7x3 (d2089 v h) b52 b63 (neg2 b49) (neg2 b91) (neg2 b89) b78
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b13 : ¬ v 13 := u3x1 (d1794 v h) (neg2 b44) (neg2 b49)
  have b6 : v 6 := u3x2 (d1857 v h) b14 b64
  have b39 : ¬ v 39 := u8x0 (d2477 v h) b13 b14 (neg2 b5) b64 (neg2 b53) (neg2 b56) b63
  have b73 : ¬ v 73 := u3x1 h.g8.c1434 (neg2 b91) b39
  have b12 : ¬ v 12 := u8x0 (d2479 v h) b73 b39 (neg2 b49) b64 (neg2 b75) b66 (neg2 b89)
  have b8 : v 8 := u3x2 (d1872 v h) b14 b12
  have b7 : ¬ v 7 := u4x1 h.g0.c12 (neg2 b5) (neg2 b6) (neg2 b8)
  have b11 : v 11 := u3x1 (d1854 v h) b7 b13
  have b48 : ¬ v 48 := u3x2 (d1793 v h) (neg2 b44) (neg2 b11)
  have b68 : v 68 := u4x3 h.g6.c1225 b46 (neg2 b75) b48
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b26 : ¬ v 26 := u12x2 (d2476 v h) (neg2 b8) b63 (neg2 b24) (neg2 b89) b13 b78 (neg2 b43) (neg2 b49) b66 b64 (neg2 b91)
  exact u4x4 h.g4.c881 b23 b26 (neg2 b67) (neg2 b68)

theorem d2482 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 26 ∨ v 59 ∨ ¬ v 24 ∨ v 61 ∨ ¬ v 45 ∨ ¬ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b40 : ¬ v 40 := u4x3 h.g2.c412 (neg2 b24) (neg2 b26) (neg2 b38)
  have b37 : ¬ v 37 := u4x0 h.g3.c532 (neg2 b38) (neg2 b44) (neg2 b45)
  exact u4x4 h.g5.c1066 b37 b40 b59 b61

theorem d2484 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 59 ∨ ¬ v 40 ∨ ¬ v 14 ∨ ¬ v 13 ∨ v 62 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b51 : ¬ v 51 := u3x1 (d1800 v h) (neg2 b13) (neg2 b56)
  have b50 : ¬ v 50 := u3x2 (d1836 v h) (neg2 b56) (neg2 b14)
  have b54 : ¬ v 54 := u4x2 h.g3.c566 (neg2 b40) (neg2 b42) (neg2 b56)
  exact u5x5 (d1702 v h) b54 b51 b50 b62 b59

theorem d2485 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 40 ∨ ¬ v 14 ∨ ¬ v 13 ∨ v 62 ∨ ¬ v 45 ∨ ¬ v 42 ∨ ¬ v 26 ∨ ¬ v 24 ∨ ¬ v 89 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b56 : ¬ v 56 := u7x0 (d2484 v h) b59 (neg2 b40) (neg2 b14) (neg2 b13) b62 (neg2 b42)
  have b52 : v 52 := u5x0 (d2004 v h) b56 (neg2 b89) b63 b78
  have b50 : ¬ v 50 := u4x2 h.g3.c569 (neg2 b43) (neg2 b45) (neg2 b52)
  have b54 : ¬ v 54 := u4x3 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b52)
  have b51 : ¬ v 51 := u4x2 h.g3.c574 (neg2 b44) (neg2 b45) (neg2 b52)
  have b80 : v 80 := u4x2 (d1595 v h) b50 b62 b54
  exact u4x4 h.g6.c1283 b51 b54 b59 (neg2 b80)

theorem d2486 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 49 ∨ ¬ v 45 ∨ v 61 ∨ ¬ v 92 ∨ ¬ v 89 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b52 : v 52 := u5x0 (d2004 v h) b56 (neg2 b89) b63 b78
  have b53 : v 53 := u5x0 (d2415 v h) b56 b78 b66 (neg2 b92)
  have b46 : ¬ v 46 := u4x1 h.g3.c579 (neg2 b45) (neg2 b52) (neg2 b53)
  have b77 : ¬ v 77 := u3x1 h.g8.c1443 (neg2 b92) b46
  exact u9x9 (d1590 v h) b66 b77 b46 (neg2 b52) b61 (neg2 b45) b49 (neg2 b24) (neg2 b68)

theorem d2487 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 50 ∨ v 49 ∨ v 62 ∨ ¬ v 45 ∨ ¬ v 92 ∨ ¬ v 89 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b80 : v 80 := u4x2 (d1595 v h) b50 b62 b54
  have b55 : v 55 := u4x2 h.g6.c1261 b50 b54 b62
  have b52 : v 52 := u3x2 h.g7.c1419 (neg2 b89) (neg2 b80)
  have b53 : v 53 := u3x2 h.g8.c1444 (neg2 b92) (neg2 b80)
  have b48 : ¬ v 48 := u4x1 h.g3.c581 (neg2 b45) (neg2 b52) (neg2 b55)
  have b46 : ¬ v 46 := u4x1 h.g3.c579 (neg2 b45) (neg2 b52) (neg2 b53)
  exact u4x4 h.g6.c1227 b46 (neg2 b75) b48 b49

theorem d2488 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ v 61 ∨ v 72 ∨ ¬ v 42 ∨ ¬ v 92 ∨ v 64 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u2x0 h.g7.c1404 b64
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b62 : ¬ v 62 := u3x1 (d1838 v h) b5 b64
  have b13 : v 13 := u3x0 (d1839 v h) b5 b64
  have b14 : v 14 := u3x0 (d1857 v h) b64 b6
  have b49 : ¬ v 49 := u3x2 (d1794 v h) (neg2 b44) (neg2 b13)
  have b36 : ¬ v 36 := u3x0 (d1824 v h) (neg2 b42) (neg2 b14)
  have b56 : v 56 := u7x0 (d2486 v h) b49 (neg2 b45) b61 (neg2 b92) (neg2 b89) (neg2 b75)
  have b50 : ¬ v 50 := u3x2 (d1836 v h) (neg2 b56) (neg2 b14)
  have b54 : v 54 := u8x0 (d2487 v h) b50 b49 b62 (neg2 b45) (neg2 b92) (neg2 b89) (neg2 b75)
  have b40 : ¬ v 40 := u4x0 h.g3.c566 (neg2 b42) (neg2 b54) (neg2 b56)
  have b41 : v 41 := u4x2 h.g5.c1045 b36 b40 b62
  have b73 : ¬ v 73 := u4x2 h.g5.c1042 b36 b40 b62
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b39 : v 39 := u3x2 h.g8.c1442 (neg2 b92) (neg2 b74)
  have b38 : v 38 := u3x2 h.g7.c1417 (neg2 b89) (neg2 b74)
  have b46 : ¬ v 46 := u4x3 h.g3.c537 (neg2 b38) (neg2 b39) (neg2 b45)
  have b48 : ¬ v 48 := u4x3 h.g3.c539 (neg2 b38) (neg2 b41) (neg2 b45)
  exact u4x4 h.g6.c1218 b46 b66 b48 b49

theorem d2493 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 26 ∨ v 72 ∨ v 36 ∨ ¬ v 38 ∨ v 42 ∨ ¬ v 89 ∨ v 62 ∨ v 49 ∨ ¬ v 45 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b68 : v 68 := u2x1 h.g8.c1437 (neg2 b92)
  have b39 : v 39 := u5x0 (d2396 v h) b42 b66 b72 (neg2 b92)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b46 : ¬ v 46 := u4x3 h.g3.c537 (neg2 b38) (neg2 b39) (neg2 b45)
  have b40 : ¬ v 40 := u4x3 h.g2.c412 (neg2 b24) (neg2 b26) (neg2 b38)
  have b48 : v 48 := u4x2 h.g6.c1218 b46 b66 b49
  have b41 : v 41 := u4x2 h.g5.c1045 b36 b40 b62
  exact u4x4 h.g3.c539 (neg2 b38) (neg2 b41) (neg2 b45) (neg2 b48)

theorem d2494 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 91 ∨ ¬ v 26 ∨ v 36 ∨ ¬ v 38 ∨ v 42 ∨ ¬ v 14 ∨ v 61 ∨ ¬ v 13 ∨ ¬ v 45 ∨ ¬ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b40 : ¬ v 40 := u4x3 h.g2.c412 (neg2 b24) (neg2 b26) (neg2 b38)
  have b59 : v 59 := u7x2 (d2482 v h) (neg2 b38) (neg2 b26) (neg2 b24) b61 (neg2 b45) (neg2 b44)
  have b60 : v 60 := u4x2 h.g5.c1041 b36 b40 b42
  have b8 : v 8 := u3x2 h.g8.c1431 (neg2 b91) (neg2 b59)
  have b7 : v 7 := u3x2 h.g8.c1430 (neg2 b91) (neg2 b60)
  exact u4x4 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8) (neg2 b14)

theorem d2496 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 40 ∨ ¬ v 67 ∨ ¬ v 38 ∨ ¬ v 89 ∨ ¬ v 45 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b22 : ¬ v 22 := u4x0 h.g2.c422 (neg2 b24) (neg2 b43) (neg2 b45)
  have b26 : ¬ v 26 := u4x1 h.g2.c412 (neg2 b24) (neg2 b38) (neg2 b40)
  exact u4x4 h.g4.c854 b22 b26 (neg2 b67) (neg2 b68)

theorem d2497 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 67 ∨ v 61 ∨ v 62 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b23 : v 23 := u4x0 h.g4.c880 b26 (neg2 b67) b61
  have b22 : v 22 := u4x0 h.g4.c853 b26 (neg2 b67) b62
  exact u4x4 h.g2.c421 (neg2 b22) (neg2 b23) (neg2 b43) (neg2 b44)

theorem d2498 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 68 ∨ ¬ v 14 ∨ ¬ v 13 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b49 : ¬ v 49 := u3x2 (d1794 v h) (neg2 b44) (neg2 b13)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b48 : ¬ v 48 := u3x2 (d1793 v h) (neg2 b44) (neg2 b11)
  have b12 : ¬ v 12 := u4x2 h.g0.c21 (neg2 b11) (neg2 b13) (neg2 b14)
  have b46 : v 46 := u4x0 h.g6.c1227 (neg2 b75) b48 b49
  have b8 : v 8 := u3x2 (d1870 v h) b68 b12
  exact u3x3 (d1827 v h) (neg2 b43) (neg2 b46) (neg2 b8)

theorem d2499 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 14 ∨ ¬ v 13 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b49 : ¬ v 49 := u3x2 (d1794 v h) (neg2 b44) (neg2 b13)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b11 : ¬ v 11 := u5x0 (d2498 v h) b68 (neg2 b14) (neg2 b13) (neg2 b75)
  have b7 : v 7 := u3x2 (d1852 v h) b68 b11
  have b46 : ¬ v 46 := u3x2 (d1791 v h) (neg2 b44) (neg2 b7)
  have b8 : ¬ v 8 := u4x2 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b14)
  have b48 : v 48 := u4x2 h.g6.c1218 b46 b66 b49
  have b12 : v 12 := u3x1 (d1870 v h) b68 b8
  exact u3x3 (d1829 v h) (neg2 b48) (neg2 b43) (neg2 b12)

theorem d2500 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 42 ∨ v 64 ∨ ¬ v 45 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b38 : v 38 := u4x0 h.g5.c1077 b63 b64 b42
  have b37 : ¬ v 37 := u4x0 h.g3.c532 (neg2 b38) (neg2 b44) (neg2 b45)
  have b72 : ¬ v 72 := u2x0 (d1882 v h) b37
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b36 : ¬ v 36 := u4x0 h.g3.c527 (neg2 b38) (neg2 b43) (neg2 b45)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u2x0 h.g7.c1404 b64
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b13 : v 13 := u3x0 (d1839 v h) b5 b64
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b14 : v 14 := u3x0 (d1857 v h) b64 b6
  have b68 : v 68 := u4x0 (d2499 v h) (neg2 b14) (neg2 b13) (neg2 b75)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b49 : ¬ v 49 := u3x2 (d1794 v h) (neg2 b44) (neg2 b13)
  have b61 : ¬ v 61 := u3x0 (d1856 v h) b64 b6
  have b62 : ¬ v 62 := u3x1 (d1838 v h) b5 b64
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b92 : ¬ v 92 := u11x0 (d2493 v h) (neg2 b26) b72 b36 (neg2 b38) b42 (neg2 b89) b62 b49 (neg2 b45) b66
  have b91 : ¬ v 91 := u11x1 (d2494 v h) (neg2 b24) (neg2 b26) b36 (neg2 b38) b42 (neg2 b14) b61 (neg2 b13) (neg2 b45) (neg2 b44)
  exact u3x3 h.g7.c1420 b90 b91 b92

theorem d2501 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 64 ∨ ¬ v 45 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u2x0 h.g7.c1404 b64
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b13 : v 13 := u3x0 (d1839 v h) b5 b64
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b14 : v 14 := u3x0 (d1857 v h) b64 b6
  have b68 : v 68 := u4x0 (d2499 v h) (neg2 b14) (neg2 b13) (neg2 b75)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b23 : ¬ v 23 := u4x0 h.g2.c427 (neg2 b24) (neg2 b44) (neg2 b45)
  have b49 : ¬ v 49 := u3x2 (d1794 v h) (neg2 b44) (neg2 b13)
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b38 : v 38 := u4x0 h.g5.c1077 b63 b64 b42
  have b26 : ¬ v 26 := u5x0 (d2500 v h) b42 b64 (neg2 b45) (neg2 b75)
  have b67 : ¬ v 67 := u4x2 h.g4.c881 b23 b26 (neg2 b68)
  have b46 : v 46 := u4x0 h.g6.c1212 b66 b67 b49
  have b39 : v 39 := u4x0 h.g6.c1104 b66 b67 b42
  exact u4x4 h.g3.c537 (neg2 b38) (neg2 b39) (neg2 b45) (neg2 b46)

theorem d2502 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 64 ∨ ¬ v 45 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b62 : ¬ v 62 := u3x1 (d1838 v h) b5 b64
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b61 : ¬ v 61 := u3x0 (d1856 v h) b64 b6
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b42 : v 42 := u4x0 (d2501 v h) b64 (neg2 b45) (neg2 b75)
  have b13 : v 13 := u3x0 (d1839 v h) b5 b64
  have b37 : ¬ v 37 := u3x0 (d1788 v h) (neg2 b42) (neg2 b13)
  have b72 : ¬ v 72 := u2x0 (d1882 v h) b37
  have b92 : ¬ v 92 := u7x4 (d2488 v h) (neg2 b45) b61 b72 (neg2 b42) b64 (neg2 b75)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b26 : v 26 := u5x0 (d2497 v h) (neg2 b67) b61 b62 (neg2 b75)
  have b14 : v 14 := u3x0 (d1857 v h) b64 b6
  have b36 : ¬ v 36 := u3x0 (d1824 v h) (neg2 b42) (neg2 b14)
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u2x0 h.g7.c1404 b64
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b68 : v 68 := u4x0 (d2499 v h) (neg2 b14) (neg2 b13) (neg2 b75)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b40 : ¬ v 40 := u7x1 (d2496 v h) (neg2 b68) (neg2 b67) (neg2 b38) (neg2 b89) (neg2 b45) (neg2 b43)
  have b59 : v 59 := u7x2 (d2482 v h) (neg2 b38) (neg2 b26) (neg2 b24) b61 (neg2 b45) (neg2 b44)
  have b60 : v 60 := u4x2 h.g5.c1039 b36 b40 b62
  have b8 : v 8 := u3x2 h.g8.c1431 (neg2 b91) (neg2 b59)
  have b7 : v 7 := u3x2 h.g8.c1430 (neg2 b91) (neg2 b60)
  exact u4x4 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8) (neg2 b14)

theorem d2503 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ ¬ v 45 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u2x0 h.g7.c1404 b64
  have b62 : ¬ v 62 := u3x1 (d1838 v h) b5 b64
  have b13 : v 13 := u3x0 (d1839 v h) b5 b64
  have b61 : ¬ v 61 := u3x0 (d1856 v h) b64 b6
  have b14 : v 14 := u3x0 (d1857 v h) b64 b6
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b68 : v 68 := u4x0 (d2499 v h) (neg2 b14) (neg2 b13) (neg2 b75)
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b42 : v 42 := u4x0 (d2501 v h) b64 (neg2 b45) (neg2 b75)
  have b37 : ¬ v 37 := u3x0 (d1788 v h) (neg2 b42) (neg2 b13)
  have b72 : ¬ v 72 := u2x0 (d1882 v h) b37
  have b92 : ¬ v 92 := u7x4 (d2488 v h) (neg2 b45) b61 b72 (neg2 b42) b64 (neg2 b75)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b26 : v 26 := u5x0 (d2497 v h) (neg2 b67) b61 b62 (neg2 b75)
  have b38 : ¬ v 38 := u4x0 (d2502 v h) b64 (neg2 b45) (neg2 b75)
  have b74 : ¬ v 74 := u3x1 h.g7.c1417 (neg2 b89) b38
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b39 : v 39 := u3x2 h.g8.c1434 (neg2 b91) (neg2 b73)
  have b40 : v 40 := u4x1 h.g5.c1069 b37 (neg2 b73) b61
  have b8 : ¬ v 8 := u4x0 h.g1.c228 (neg2 b14) (neg2 b39) (neg2 b42)
  have b59 : v 59 := u11x0 (d2485 v h) (neg2 b40) (neg2 b14) (neg2 b13) b62 (neg2 b45) (neg2 b42) (neg2 b26) (neg2 b24) (neg2 b89) (neg2 b75)
  exact u3x3 h.g8.c1431 (neg2 b91) (neg2 b59) b8

theorem d2504 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b37 : v 37 := u2x1 (d1882 v h) (neg2 b72)
  exact u3x3 (d1574 v h) (neg2 b75) (neg2 b37) (neg2 b36)

theorem d2505 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 49 ∨ ¬ v 42 ∨ ¬ v 73 ∨ ¬ v 89 ∨ ¬ v 45 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b64 : v 64 := u3x0 (d2503 v h) (neg2 b45) (neg2 b75)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b18 : v 18 := u4x0 (d1911 v h) b90 (neg2 b64) (neg2 b65)
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b36 : ¬ v 36 := u3x0 (d1824 v h) (neg2 b42) (neg2 b14)
  have b40 : v 40 := u4x1 h.g5.c1042 b36 (neg2 b73) b62
  have b39 : ¬ v 39 := u4x2 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b40)
  have b91 : ¬ v 91 := u3x0 h.g8.c1434 (neg2 b73) b39
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b56 : v 56 := u7x0 (d2486 v h) b49 (neg2 b45) b61 (neg2 b92) (neg2 b89) (neg2 b75)
  have b50 : ¬ v 50 := u3x2 (d1836 v h) (neg2 b56) (neg2 b14)
  have b54 : ¬ v 54 := u4x2 h.g3.c566 (neg2 b40) (neg2 b42) (neg2 b56)
  exact u8x8 (d2487 v h) b54 b50 b49 b62 (neg2 b45) (neg2 b92) (neg2 b89) (neg2 b75)

theorem d2506 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 42 ∨ ¬ v 73 ∨ ¬ v 89 ∨ ¬ v 45 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b64 : v 64 := u3x0 (d2503 v h) (neg2 b45) (neg2 b75)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b18 : v 18 := u4x0 (d1911 v h) b90 (neg2 b64) (neg2 b65)
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b49 : ¬ v 49 := u3x2 (d1794 v h) (neg2 b44) (neg2 b13)
  have b37 : ¬ v 37 := u3x0 (d1788 v h) (neg2 b42) (neg2 b13)
  have b14 : ¬ v 14 := u7x0 (d2505 v h) b49 (neg2 b42) (neg2 b73) (neg2 b89) (neg2 b45) (neg2 b75)
  have b40 : v 40 := u4x1 h.g5.c1069 b37 (neg2 b73) b61
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  have b39 : ¬ v 39 := u4x2 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b40)
  have b91 : ¬ v 91 := u3x0 h.g8.c1434 (neg2 b73) b39
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b56 : v 56 := u7x0 (d2486 v h) b49 (neg2 b45) b61 (neg2 b92) (neg2 b89) (neg2 b75)
  have b51 : ¬ v 51 := u3x1 (d1800 v h) (neg2 b13) (neg2 b56)
  have b54 : ¬ v 54 := u4x2 h.g3.c566 (neg2 b40) (neg2 b42) (neg2 b56)
  exact u4x4 h.g6.c1282 b51 b54 b59 b61

theorem d2507 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 59 ∨ v 60 ∨ v 61 ∨ v 62 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b50 : v 50 := u4x0 h.g6.c1255 b54 b60 b62
  have b51 : v 51 := u4x0 h.g6.c1282 b54 b59 b61
  exact u4x4 h.g3.c568 (neg2 b43) (neg2 b44) (neg2 b50) (neg2 b51)

theorem d2508 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 73 ∨ v 61 ∨ v 62 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u4x0 h.g5.c1042 b40 (neg2 b73) b62
  have b37 : v 37 := u4x0 h.g5.c1069 b40 (neg2 b73) b61
  exact u3x3 (d1574 v h) (neg2 b75) (neg2 b37) (neg2 b36)

theorem d2509 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 40 ∨ v 60 ∨ ¬ v 42 ∨ v 61 ∨ v 62 ∨ v 6 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b54 : ¬ v 54 := u4x2 h.g3.c566 (neg2 b40) (neg2 b42) (neg2 b56)
  have b50 : v 50 := u4x0 h.g6.c1255 b54 b60 b62
  have b59 : v 59 := u6x1 (d2507 v h) b54 b60 b61 b62 (neg2 b75)
  have b14 : ¬ v 14 := u3x1 (d1836 v h) (neg2 b56) (neg2 b50)
  exact u4x4 h.g3.c702 b6 b63 (neg2 b59) b14

theorem d2510 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 24 ∨ ¬ v 26 ∨ v 38 ∨ ¬ v 45 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b74 : ¬ v 74 := u3x1 h.g7.c1417 (neg2 b89) b38
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b42 : v 42 := u4x3 h.g5.c1080 b38 b63 (neg2 b73)
  have b13 : ¬ v 13 := u6x0 (d2506 v h) (neg2 b42) (neg2 b73) (neg2 b89) (neg2 b45) (neg2 b75)
  have b60 : ¬ v 60 := u3x2 (d1842 v h) b5 b13
  have b40 : v 40 := u5x0 (d2508 v h) (neg2 b73) b61 b62 (neg2 b75)
  have b56 : ¬ v 56 := u8x0 (d2509 v h) (neg2 b40) b60 (neg2 b42) b61 b62 b6 (neg2 b75)
  have b52 : v 52 := u5x0 (d2004 v h) b56 (neg2 b89) b63 b78
  have b50 : ¬ v 50 := u4x2 h.g3.c569 (neg2 b43) (neg2 b45) (neg2 b52)
  have b54 : ¬ v 54 := u4x3 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b52)
  exact u4x4 h.g6.c1255 b50 b54 b60 b62

theorem d2511 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 61 ∨ ¬ v 88 ∨ ¬ v 45 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b60 : ¬ v 60 := u3x1 h.g7.c1405 (neg2 b88) b5
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b62 : v 62 := u6x4 (d2507 v h) b54 b59 b60 b61 (neg2 b75)
  have b51 : v 51 := u4x0 h.g6.c1282 b54 b59 b61
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  have b55 : ¬ v 55 := u3x2 (d1799 v h) (neg2 b51) (neg2 b11)
  have b52 : ¬ v 52 := u4x3 h.g3.c574 (neg2 b44) (neg2 b45) (neg2 b51)
  exact u5x5 (d1990 v h) b52 (neg2 b88) b55 b63 b78

theorem d2512 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 41 ∨ ¬ v 74 ∨ ¬ v 88 ∨ ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 45 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b60 : ¬ v 60 := u3x1 h.g7.c1405 (neg2 b88) b5
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b54 : v 54 := u5x0 (d2511 v h) b61 (neg2 b88) (neg2 b45) (neg2 b75)
  have b40 : ¬ v 40 := u8x2 (d2229 v h) (neg2 b54) (neg2 b41) (neg2 b88) (neg2 b26) (neg2 b24) b78 b63
  have b37 : v 37 := u4x0 h.g5.c1066 b40 b59 b61
  have b36 : v 36 := u4x0 h.g5.c1040 b40 b60 (neg2 b74)
  exact u3x3 (d1574 v h) (neg2 b75) (neg2 b37) (neg2 b36)

theorem d2513 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 12 ∨ ¬ v 88 ∨ ¬ v 45 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b52 : ¬ v 52 := u4x3 h.g3.c569 (neg2 b43) (neg2 b45) (neg2 b50)
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  exact u5x5 (d1990 v h) b52 (neg2 b88) b55 b63 b78

theorem d2514 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 26 ∨ v 38 ∨ ¬ v 45 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b89 : ¬ v 89 := u6x0 (d2510 v h) (neg2 b24) (neg2 b26) b38 (neg2 b45) (neg2 b75)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b60 : ¬ v 60 := u3x1 h.g7.c1405 (neg2 b88) b5
  have b73 : ¬ v 73 := u3x1 h.g7.c1409 (neg2 b88) b38
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b41 : v 41 := u4x2 h.g5.c1082 b38 b63 (neg2 b74)
  have b61 : v 61 := u8x0 (d2512 v h) (neg2 b41) (neg2 b74) (neg2 b88) (neg2 b24) (neg2 b26) (neg2 b45) (neg2 b75)
  have b12 : v 12 := u3x1 (d1862 v h) (neg2 b61) b6
  have b48 : ¬ v 48 := u3x0 (d1829 v h) (neg2 b43) (neg2 b12)
  have b36 : ¬ v 36 := u3x2 (d1823 v h) (neg2 b41) (neg2 b12)
  have b40 : v 40 := u4x1 h.g5.c1040 b36 b60 (neg2 b74)
  have b54 : ¬ v 54 := u8x0 (d2229 v h) (neg2 b41) (neg2 b40) (neg2 b88) (neg2 b26) (neg2 b24) b78 b63
  have b50 : ¬ v 50 := u5x0 (d2513 v h) (neg2 b12) (neg2 b88) (neg2 b45) (neg2 b75)
  have b62 : v 62 := u4x3 h.g6.c1255 b50 b54 b60
  have b56 : v 56 := u4x3 h.g6.c1257 b50 b54 b60
  have b79 : v 79 := u4x2 (d1672 v h) b50 b54 b60
  have b52 : v 52 := u3x2 h.g7.c1411 (neg2 b88) (neg2 b79)
  have b49 : ¬ v 49 := u4x1 h.g3.c582 (neg2 b45) (neg2 b52) (neg2 b56)
  have b46 : v 46 := u4x0 h.g6.c1227 (neg2 b75) b48 b49
  have b7 : ¬ v 7 := u3x1 (d1791 v h) (neg2 b44) (neg2 b46)
  have b91 : ¬ v 91 := u5x3 (d2182 v h) (neg2 b79) (neg2 b45) (neg2 b88) (neg2 b46)
  have b92 : ¬ v 92 := u3x0 h.g8.c1438 (neg2 b62) b7
  exact u3x3 h.g7.c1420 b90 b91 b92

theorem d2515 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 38 ∨ ¬ v 67 ∨ ¬ v 45 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b64 : v 64 := u3x0 (d2503 v h) (neg2 b45) (neg2 b75)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b65 : v 65 := u4x3 h.g4.c889 b24 b63 (neg2 b67)
  have b68 : ¬ v 68 := u4x3 h.g4.c890 b24 b63 (neg2 b67)
  have b88 : ¬ v 88 := u3x0 h.g7.c1407 (neg2 b67) b24
  have b18 : v 18 := u4x0 (d1911 v h) b90 (neg2 b64) (neg2 b65)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b74 : ¬ v 74 := u3x1 h.g7.c1417 (neg2 b89) b38
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b39 : v 39 := u4x0 h.g6.c1105 b66 (neg2 b73) b68
  have b40 : v 40 := u5x0 (d2508 v h) (neg2 b73) b61 b62 (neg2 b75)
  exact u4x4 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39) (neg2 b40)

theorem d2516 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ ¬ v 67 ∨ ¬ v 45 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b24 : v 24 := u5x0 (d2515 v h) b38 (neg2 b67) (neg2 b45) (neg2 b75)
  have b22 : ¬ v 22 := u4x0 h.g2.c422 (neg2 b24) (neg2 b43) (neg2 b45)
  have b23 : ¬ v 23 := u4x0 h.g2.c427 (neg2 b24) (neg2 b44) (neg2 b45)
  have b26 : ¬ v 26 := u5x1 (d2514 v h) (neg2 b24) b38 (neg2 b45) (neg2 b75)
  have b68 : ¬ v 68 := u4x3 h.g4.c881 b23 b26 (neg2 b67)
  have b61 : v 61 := u4x3 h.g4.c880 b23 b26 (neg2 b67)
  have b28 : v 28 := u4x3 h.g4.c882 b23 b26 (neg2 b67)
  have b62 : v 62 := u4x3 h.g4.c853 b22 b26 (neg2 b67)
  have b92 : ¬ v 92 := u2x0 h.g8.c1437 b68
  have b89 : ¬ v 89 := u3x0 h.g7.c1414 (neg2 b61) b6
  have b12 : v 12 := u3x1 (d1862 v h) (neg2 b61) b6
  have b49 : ¬ v 49 := u4x3 h.g2.c435 (neg2 b24) (neg2 b28) (neg2 b45)
  have b60 : ¬ v 60 := u3x2 (d1841 v h) b5 (neg2 b62)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b48 : ¬ v 48 := u3x0 (d1829 v h) (neg2 b43) (neg2 b12)
  have b50 : ¬ v 50 := u5x0 (d2513 v h) (neg2 b12) (neg2 b88) (neg2 b45) (neg2 b75)
  have b46 : v 46 := u4x0 h.g6.c1227 (neg2 b75) b48 b49
  have b73 : ¬ v 73 := u3x1 h.g7.c1409 (neg2 b88) b38
  have b79 : ¬ v 79 := u5x0 (d2182 v h) (neg2 b45) (neg2 b88) (neg2 b91) (neg2 b46)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b54 : v 54 := u4x1 (d1672 v h) b50 b79 b60
  have b41 : v 41 := u4x2 h.g5.c1082 b38 b63 (neg2 b74)
  have b36 : ¬ v 36 := u3x2 (d1823 v h) (neg2 b41) (neg2 b12)
  have b40 : v 40 := u4x1 h.g5.c1040 b36 b60 (neg2 b74)
  have b55 : ¬ v 55 := u4x3 h.g3.c565 (neg2 b40) (neg2 b41) (neg2 b54)
  have b52 : v 52 := u5x0 (d1990 v h) (neg2 b88) b55 b63 b78
  have b53 : v 53 := u4x0 h.g7.c1324 b66 b55 b68
  exact u4x4 h.g3.c579 (neg2 b45) (neg2 b46) (neg2 b52) (neg2 b53)

theorem d2517 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 12 ∨ ¬ v 88 ∨ ¬ v 67 ∨ ¬ v 45 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b50 : ¬ v 50 := u5x0 (d2513 v h) (neg2 b12) (neg2 b88) (neg2 b45) (neg2 b75)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b48 : ¬ v 48 := u3x0 (d1829 v h) (neg2 b43) (neg2 b12)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b23 : ¬ v 23 := u4x0 h.g2.c427 (neg2 b24) (neg2 b44) (neg2 b45)
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b60 : ¬ v 60 := u3x1 h.g7.c1405 (neg2 b88) b5
  have b38 : v 38 := u4x0 (d2516 v h) (neg2 b67) (neg2 b45) (neg2 b75)
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b26 : ¬ v 26 := u4x1 h.g2.c412 (neg2 b24) (neg2 b38) (neg2 b40)
  have b68 : ¬ v 68 := u4x3 h.g4.c881 b23 b26 (neg2 b67)
  have b28 : v 28 := u4x3 h.g4.c882 b23 b26 (neg2 b67)
  have b92 : ¬ v 92 := u2x0 h.g8.c1437 b68
  have b46 : v 46 := u4x0 h.g6.c1225 (neg2 b75) b48 b68
  have b42 : ¬ v 42 := u4x3 h.g2.c414 (neg2 b24) (neg2 b28) (neg2 b38)
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b79 : ¬ v 79 := u5x0 (d2182 v h) (neg2 b45) (neg2 b88) (neg2 b91) (neg2 b46)
  have b39 : ¬ v 39 := u4x1 h.g3.c537 (neg2 b38) (neg2 b45) (neg2 b46)
  have b41 : v 41 := u4x2 h.g6.c1110 b39 b66 b42
  have b54 : v 54 := u4x1 (d1672 v h) b50 b79 b60
  have b52 : ¬ v 52 := u4x2 h.g3.c559 (neg2 b38) (neg2 b40) (neg2 b54)
  have b55 : ¬ v 55 := u4x3 h.g3.c565 (neg2 b40) (neg2 b41) (neg2 b54)
  exact u5x5 (d1990 v h) b52 (neg2 b88) b55 b63 b78

theorem d2518 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 88 ∨ ¬ v 67 ∨ ¬ v 45 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b60 : ¬ v 60 := u3x1 h.g7.c1405 (neg2 b88) b5
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b38 : v 38 := u4x0 (d2516 v h) (neg2 b67) (neg2 b45) (neg2 b75)
  have b36 : ¬ v 36 := u4x0 h.g3.c527 (neg2 b38) (neg2 b43) (neg2 b45)
  have b37 : ¬ v 37 := u4x0 h.g3.c532 (neg2 b38) (neg2 b44) (neg2 b45)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b48 : ¬ v 48 := u3x0 (d1829 v h) (neg2 b43) (neg2 b12)
  have b40 : ¬ v 40 := u6x0 (d2517 v h) (neg2 b12) (neg2 b88) (neg2 b67) (neg2 b45) (neg2 b75)
  have b74 : ¬ v 74 := u4x3 h.g5.c1067 b37 b40 b59
  have b42 : v 42 := u4x3 h.g5.c1068 b37 b40 b59
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b49 : ¬ v 49 := u4x3 h.g3.c540 (neg2 b38) (neg2 b42) (neg2 b45)
  have b46 : v 46 := u4x0 h.g6.c1227 (neg2 b75) b48 b49
  have b7 : ¬ v 7 := u3x1 (d1791 v h) (neg2 b44) (neg2 b46)
  have b39 : ¬ v 39 := u4x1 h.g3.c537 (neg2 b38) (neg2 b45) (neg2 b46)
  have b91 : ¬ v 91 := u3x0 h.g8.c1434 (neg2 b73) b39
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b62 : v 62 := u4x3 h.g5.c1039 b36 b40 b60
  exact u3x3 h.g8.c1438 (neg2 b92) (neg2 b62) b7

theorem d2519 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 67 ∨ ¬ v 45 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b38 : v 38 := u4x0 (d2516 v h) (neg2 b67) (neg2 b45) (neg2 b75)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b23 : ¬ v 23 := u4x0 h.g2.c427 (neg2 b24) (neg2 b44) (neg2 b45)
  have b12 : ¬ v 12 := u5x0 (d2518 v h) (neg2 b88) (neg2 b67) (neg2 b45) (neg2 b75)
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  have b26 : v 26 := u4x1 h.g4.c880 b23 (neg2 b67) b61
  exact u7x7 (d2482 v h) (neg2 b38) (neg2 b26) b59 (neg2 b24) b61 (neg2 b45) (neg2 b44)

theorem d2521 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 14 ∨ v 12 ∨ v 5 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b49 : ¬ v 49 := u3x1 (d1830 v h) (neg2 b43) (neg2 b14)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b8 : v 8 := u3x2 (d1870 v h) b68 b12
  have b13 : ¬ v 13 := u4x2 (d2499 v h) b68 (neg2 b14) (neg2 b75)
  have b46 : ¬ v 46 := u3x1 (d1827 v h) (neg2 b43) (neg2 b8)
  have b11 : v 11 := u3x1 (d1845 v h) b5 b13
  have b48 : v 48 := u4x2 h.g6.c1218 b46 b66 b49
  exact u3x3 (d1793 v h) (neg2 b44) (neg2 b11) (neg2 b48)

theorem d2522 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 67 ∨ ¬ v 45 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u4x0 (d2519 v h) (neg2 b67) (neg2 b45) (neg2 b75)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b38 : v 38 := u4x0 (d2516 v h) (neg2 b67) (neg2 b45) (neg2 b75)
  have b36 : ¬ v 36 := u4x0 h.g3.c527 (neg2 b38) (neg2 b43) (neg2 b45)
  have b37 : ¬ v 37 := u4x0 h.g3.c532 (neg2 b38) (neg2 b44) (neg2 b45)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b14 : v 14 := u3x0 (d1863 v h) b12 b6
  have b49 : ¬ v 49 := u3x1 (d1830 v h) (neg2 b43) (neg2 b14)
  have b68 : v 68 := u5x0 (d2521 v h) (neg2 b14) b12 b5 (neg2 b75)
  have b40 : ¬ v 40 := u7x1 (d2496 v h) (neg2 b68) (neg2 b67) (neg2 b38) (neg2 b89) (neg2 b45) (neg2 b43)
  have b73 : ¬ v 73 := u4x2 h.g5.c1069 b37 b40 b61
  have b41 : v 41 := u4x2 h.g5.c1072 b37 b40 b61
  have b60 : v 60 := u4x2 h.g5.c1039 b36 b40 b62
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b48 : ¬ v 48 := u4x3 h.g3.c539 (neg2 b38) (neg2 b41) (neg2 b45)
  have b46 : v 46 := u4x0 h.g6.c1227 (neg2 b75) b48 b49
  have b7 : ¬ v 7 := u3x1 (d1791 v h) (neg2 b44) (neg2 b46)
  have b39 : ¬ v 39 := u4x1 h.g3.c537 (neg2 b38) (neg2 b45) (neg2 b46)
  have b91 : ¬ v 91 := u3x0 h.g8.c1430 (neg2 b60) b7
  have b92 : ¬ v 92 := u3x0 h.g8.c1442 (neg2 b74) b39
  exact u3x3 h.g7.c1420 b90 b91 b92

theorem d2523 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 46 ∨ ¬ v 67 ∨ ¬ v 45 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b38 : v 38 := u4x0 (d2516 v h) (neg2 b67) (neg2 b45) (neg2 b75)
  have b39 : ¬ v 39 := u4x1 h.g3.c537 (neg2 b38) (neg2 b45) (neg2 b46)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b8 : ¬ v 8 := u3x2 (d1827 v h) (neg2 b43) (neg2 b46)
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u4x0 (d2519 v h) (neg2 b67) (neg2 b45) (neg2 b75)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b26 : v 26 := u5x0 (d2497 v h) (neg2 b67) b61 b62 (neg2 b75)
  have b37 : ¬ v 37 := u4x0 h.g3.c532 (neg2 b38) (neg2 b44) (neg2 b45)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b40 : ¬ v 40 := u7x1 (d2496 v h) (neg2 b68) (neg2 b67) (neg2 b38) (neg2 b89) (neg2 b45) (neg2 b43)
  have b59 : v 59 := u7x2 (d2482 v h) (neg2 b38) (neg2 b26) (neg2 b24) b61 (neg2 b45) (neg2 b44)
  have b73 : ¬ v 73 := u4x2 h.g5.c1069 b37 b40 b61
  have b91 : ¬ v 91 := u3x0 h.g8.c1431 (neg2 b59) b8
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  exact u3x3 h.g8.c1442 (neg2 b92) (neg2 b74) b39

theorem d2524 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 67 ∨ ¬ v 45 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b88 : ¬ v 88 := u4x0 (d2519 v h) (neg2 b67) (neg2 b45) (neg2 b75)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b26 : v 26 := u5x0 (d2497 v h) (neg2 b67) b61 b62 (neg2 b75)
  have b38 : v 38 := u4x0 (d2516 v h) (neg2 b67) (neg2 b45) (neg2 b75)
  have b37 : ¬ v 37 := u4x0 h.g3.c532 (neg2 b38) (neg2 b44) (neg2 b45)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b7 : ¬ v 7 := u3x1 (d1791 v h) (neg2 b44) (neg2 b46)
  have b8 : ¬ v 8 := u3x2 (d1827 v h) (neg2 b43) (neg2 b46)
  have b68 : ¬ v 68 := u5x0 (d2523 v h) (neg2 b46) (neg2 b67) (neg2 b45) (neg2 b75)
  have b59 : ¬ v 59 := u3x0 (d1867 v h) b68 b8
  have b60 : ¬ v 60 := u3x0 (d1849 v h) b68 b7
  have b24 : ¬ v 24 := u7x3 (d2482 v h) (neg2 b38) (neg2 b26) b59 b61 (neg2 b45) (neg2 b44)
  have b40 : v 40 := u4x1 h.g5.c1066 b37 b59 b61
  have b54 : v 54 := u6x0 (d2507 v h) b59 b60 b61 b62 (neg2 b75)
  have b28 : v 28 := u4x3 h.g4.c891 b24 b63 (neg2 b67)
  have b56 : ¬ v 56 := u4x3 h.g2.c461 (neg2 b26) (neg2 b28) (neg2 b54)
  have b52 : ¬ v 52 := u4x2 h.g3.c559 (neg2 b38) (neg2 b40) (neg2 b54)
  exact u5x5 (d2004 v h) b52 b56 (neg2 b89) b63 b78

theorem d2525 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 45 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b38 : v 38 := u4x0 (d2516 v h) (neg2 b67) (neg2 b45) (neg2 b75)
  have b36 : ¬ v 36 := u4x0 h.g3.c527 (neg2 b38) (neg2 b43) (neg2 b45)
  have b88 : ¬ v 88 := u4x0 (d2519 v h) (neg2 b67) (neg2 b45) (neg2 b75)
  have b89 : v 89 := u3x2 h.g7.c1395 b87 b88
  have b12 : v 12 := u4x0 (d2522 v h) (neg2 b67) (neg2 b45) (neg2 b75)
  have b48 : ¬ v 48 := u3x0 (d1829 v h) (neg2 b43) (neg2 b12)
  have b46 : ¬ v 46 := u4x0 (d2524 v h) (neg2 b67) (neg2 b45) (neg2 b75)
  have b49 : v 49 := u4x3 h.g6.c1218 b46 b66 b48
  have b68 : v 68 := u4x3 h.g6.c1225 b46 (neg2 b75) b48
  have b13 : ¬ v 13 := u3x1 (d1794 v h) (neg2 b44) (neg2 b49)
  have b42 : ¬ v 42 := u4x1 h.g3.c540 (neg2 b38) (neg2 b45) (neg2 b49)
  have b40 : ¬ v 40 := u7x1 (d2496 v h) (neg2 b68) (neg2 b67) (neg2 b38) (neg2 b89) (neg2 b45) (neg2 b43)
  have b60 : ¬ v 60 := u3x2 (d1842 v h) b5 b13
  exact u4x4 h.g5.c1041 b36 b40 b60 b42

theorem d2526 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 45 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b67 : ¬ v 67 := u3x0 (d2525 v h) (neg2 b45) (neg2 b75)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b13 : ¬ v 13 := u3x1 (d1794 v h) (neg2 b44) (neg2 b49)
  have b12 : v 12 := u4x2 h.g4.c705 b6 b63 b14
  have b8 : v 8 := u3x2 (d1866 v h) b67 b14
  exact u5x5 (d2068 v h) b13 b5 (neg2 b8) b67 (neg2 b12)

theorem d2527 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 12 ∨ ¬ v 45 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b64 : v 64 := u3x0 (d2503 v h) (neg2 b45) (neg2 b75)
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b67 : ¬ v 67 := u3x0 (d2525 v h) (neg2 b45) (neg2 b75)
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b49 : ¬ v 49 := u3x0 (d2526 v h) (neg2 b45) (neg2 b75)
  have b46 : v 46 := u4x0 h.g6.c1212 b66 b67 b49
  have b8 : ¬ v 8 := u3x2 (d1827 v h) (neg2 b43) (neg2 b46)
  have b14 : v 14 := u3x1 (d1866 v h) b67 b8
  have b7 : ¬ v 7 := u3x1 (d1791 v h) (neg2 b44) (neg2 b46)
  have b13 : v 13 := u3x0 (d1848 v h) b67 b7
  have b11 : ¬ v 11 := u4x0 h.g0.c21 (neg2 b13) (neg2 b12) (neg2 b14)
  have b65 : v 65 := u3x2 (d1843 v h) b5 b11
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b18 : v 18 := u4x0 (d1911 v h) b90 (neg2 b64) (neg2 b65)
  have b91 : ¬ v 91 := u2x0 h.g8.c1429 b67
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b62 : ¬ v 62 := u3x1 h.g8.c1438 (neg2 b92) b7
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b37 : ¬ v 37 := u4x0 h.g3.c532 (neg2 b38) (neg2 b44) (neg2 b45)
  have b39 : ¬ v 39 := u4x1 h.g3.c537 (neg2 b38) (neg2 b45) (neg2 b46)
  have b42 : v 42 := u4x3 h.g6.c1104 b39 b66 b67
  have b74 : ¬ v 74 := u4x3 h.g6.c1103 b39 b66 b67
  have b41 : ¬ v 41 := u4x2 h.g1.c231 (neg2 b12) (neg2 b14) (neg2 b42)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b40 : v 40 := u4x1 h.g5.c1072 b37 b41 b61
  have b89 : ¬ v 89 := u7x4 (d2505 v h) (neg2 b14) b49 (neg2 b42) (neg2 b73) (neg2 b45) (neg2 b75)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b54 : v 54 := u5x0 (d2511 v h) b61 (neg2 b88) (neg2 b45) (neg2 b75)
  have b56 : ¬ v 56 := u7x0 (d2484 v h) b59 (neg2 b40) (neg2 b14) (neg2 b13) b62 (neg2 b42)
  have b53 : ¬ v 53 := u4x2 h.g1.c373 (neg2 b18) (neg2 b19) (neg2 b54)
  exact u5x5 (d2415 v h) b53 b56 b78 b66 (neg2 b92)

theorem d2528 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 38 ∨ ¬ v 45 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b67 : ¬ v 67 := u3x0 (d2525 v h) (neg2 b45) (neg2 b75)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b49 : ¬ v 49 := u3x0 (d2526 v h) (neg2 b45) (neg2 b75)
  have b46 : v 46 := u4x0 h.g6.c1212 b66 b67 b49
  have b8 : ¬ v 8 := u3x2 (d1827 v h) (neg2 b43) (neg2 b46)
  have b14 : v 14 := u3x1 (d1866 v h) b67 b8
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b42 : v 42 := u4x3 h.g6.c1104 b39 b66 b67
  have b74 : ¬ v 74 := u4x3 h.g6.c1103 b39 b66 b67
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b88 : ¬ v 88 := u3x0 h.g7.c1409 (neg2 b73) b38
  have b89 : ¬ v 89 := u7x4 (d2505 v h) (neg2 b14) b49 (neg2 b42) (neg2 b73) (neg2 b45) (neg2 b75)
  exact u3x3 h.g7.c1395 b87 b88 b89

theorem d2529 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 45 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b67 : ¬ v 67 := u3x0 (d2525 v h) (neg2 b45) (neg2 b75)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b49 : ¬ v 49 := u3x0 (d2526 v h) (neg2 b45) (neg2 b75)
  have b46 : v 46 := u4x0 h.g6.c1212 b66 b67 b49
  have b8 : ¬ v 8 := u3x2 (d1827 v h) (neg2 b43) (neg2 b46)
  have b14 : v 14 := u3x1 (d1866 v h) b67 b8
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b91 : ¬ v 91 := u2x0 h.g8.c1429 b67
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b7 : ¬ v 7 := u3x1 (d1791 v h) (neg2 b44) (neg2 b46)
  have b13 : v 13 := u3x0 (d1848 v h) b67 b7
  have b64 : v 64 := u3x0 (d2503 v h) (neg2 b45) (neg2 b75)
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b11 : ¬ v 11 := u4x0 h.g0.c21 (neg2 b13) (neg2 b12) (neg2 b14)
  have b65 : v 65 := u3x2 (d1843 v h) b5 b11
  have b18 : v 18 := u4x0 (d1911 v h) b90 (neg2 b64) (neg2 b65)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b38 : ¬ v 38 := u4x0 (d2527 v h) (neg2 b12) (neg2 b45) (neg2 b75)
  have b39 : v 39 := u4x0 (d2528 v h) b38 (neg2 b45) (neg2 b75)
  have b40 : ¬ v 40 := u4x3 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39)
  have b37 : ¬ v 37 := u4x0 h.g3.c533 (neg2 b39) (neg2 b44) (neg2 b46)
  have b73 : ¬ v 73 := u4x2 h.g5.c1069 b37 b40 b61
  have b59 : v 59 := u4x2 h.g5.c1066 b37 b40 b61
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b88 : ¬ v 88 := u3x0 h.g7.c1406 (neg2 b59) b6
  have b89 : ¬ v 89 := u3x0 h.g7.c1417 (neg2 b74) b38
  exact u3x3 h.g7.c1395 b87 b88 b89

theorem d2530 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ ¬ v 45 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b64 : v 64 := u3x0 (d2503 v h) (neg2 b45) (neg2 b75)
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b12 : ¬ v 12 := u3x0 (d2529 v h) (neg2 b45) (neg2 b75)
  have b65 : v 65 := u3x1 (d1861 v h) b12 b6
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b18 : v 18 := u4x0 (d1911 v h) b90 (neg2 b64) (neg2 b65)
  have b67 : ¬ v 67 := u3x0 (d2525 v h) (neg2 b45) (neg2 b75)
  have b91 : ¬ v 91 := u2x0 h.g8.c1429 b67
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b49 : ¬ v 49 := u3x0 (d2526 v h) (neg2 b45) (neg2 b75)
  have b46 : v 46 := u4x0 h.g6.c1212 b66 b67 b49
  have b8 : ¬ v 8 := u3x2 (d1827 v h) (neg2 b43) (neg2 b46)
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b39 : v 39 := u4x0 (d2528 v h) b38 (neg2 b45) (neg2 b75)
  have b40 : ¬ v 40 := u4x3 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39)
  have b37 : ¬ v 37 := u4x0 h.g3.c533 (neg2 b39) (neg2 b44) (neg2 b46)
  have b73 : ¬ v 73 := u4x2 h.g5.c1069 b37 b40 b61
  have b59 : v 59 := u4x2 h.g5.c1066 b37 b40 b61
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b88 : ¬ v 88 := u3x0 h.g7.c1406 (neg2 b59) b6
  have b89 : ¬ v 89 := u3x0 h.g7.c1417 (neg2 b74) b38
  exact u3x3 h.g7.c1395 b87 b88 b89

theorem d2531 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b6 : ¬ v 6 := u3x2 (d1826 v h) (neg2 b45) (neg2 b43)
  have b64 : v 64 := u3x0 (d2503 v h) (neg2 b45) (neg2 b75)
  have b67 : ¬ v 67 := u3x0 (d2525 v h) (neg2 b45) (neg2 b75)
  have b91 : ¬ v 91 := u2x0 h.g8.c1429 b67
  have b92 : v 92 := u3x2 h.g7.c1420 b90 b91
  have b49 : ¬ v 49 := u3x0 (d2526 v h) (neg2 b45) (neg2 b75)
  have b46 : v 46 := u4x0 h.g6.c1212 b66 b67 b49
  have b7 : ¬ v 7 := u3x1 (d1791 v h) (neg2 b44) (neg2 b46)
  have b8 : ¬ v 8 := u3x2 (d1827 v h) (neg2 b43) (neg2 b46)
  have b62 : ¬ v 62 := u3x1 h.g8.c1438 (neg2 b92) b7
  have b13 : v 13 := u3x0 (d1848 v h) b67 b7
  have b61 : ¬ v 61 := u3x1 h.g8.c1439 (neg2 b92) b8
  have b14 : v 14 := u3x1 (d1866 v h) b67 b8
  have b12 : ¬ v 12 := u3x0 (d2529 v h) (neg2 b45) (neg2 b75)
  have b65 : v 65 := u3x1 (d1861 v h) b12 b6
  have b18 : v 18 := u4x0 (d1911 v h) b90 (neg2 b64) (neg2 b65)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  have b38 : v 38 := u3x0 (d2530 v h) (neg2 b45) (neg2 b75)
  have b39 : ¬ v 39 := u4x1 h.g3.c537 (neg2 b38) (neg2 b45) (neg2 b46)
  have b42 : v 42 := u4x3 h.g6.c1104 b39 b66 b67
  have b74 : ¬ v 74 := u4x3 h.g6.c1103 b39 b66 b67
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b40 : v 40 := u5x0 (d2508 v h) (neg2 b73) b61 b62 (neg2 b75)
  have b89 : ¬ v 89 := u7x4 (d2505 v h) (neg2 b14) b49 (neg2 b42) (neg2 b73) (neg2 b45) (neg2 b75)
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b54 : v 54 := u5x0 (d2511 v h) b61 (neg2 b88) (neg2 b45) (neg2 b75)
  have b56 : ¬ v 56 := u7x0 (d2484 v h) b59 (neg2 b40) (neg2 b14) (neg2 b13) b62 (neg2 b42)
  have b53 : ¬ v 53 := u4x2 h.g1.c373 (neg2 b18) (neg2 b19) (neg2 b54)
  exact u5x5 (d2415 v h) b53 b56 b78 b66 (neg2 b92)

theorem d2540 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ ¬ v 7 ∨ ¬ v 8 ∨ v 61 ∨ v 54 ∨ ¬ v 92 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b53 : v 53 := u5x0 (d2415 v h) b56 b78 b66 (neg2 b92)
  have b50 : ¬ v 50 := u3x2 (d1833 v h) (neg2 b8) (neg2 b53)
  have b51 : ¬ v 51 := u3x0 (d1797 v h) (neg2 b7) (neg2 b53)
  have b60 : v 60 := u4x2 h.g6.c1257 b50 b54 b56
  have b59 : v 59 := u4x2 h.g6.c1282 b51 b54 b61
  exact u7x7 (d1482 v h) b54 (neg2 b8) (neg2 b59) (neg2 b60) (neg2 b7) b51 (neg2 b53)

theorem d2547 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ v 26 ∨ ¬ v 67 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b22 : v 22 := u4x0 h.g4.c855 b26 (neg2 b67) b28
  have b23 : v 23 := u4x0 h.g4.c882 b26 (neg2 b67) b28
  exact u4x4 h.g2.c421 (neg2 b22) (neg2 b23) (neg2 b43) (neg2 b44)

theorem d2548 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 28 ∨ ¬ v 24 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b45 : ¬ v 45 := u2x0 (d2531 v h) (neg2 b75)
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b5 : ¬ v 5 := u3x1 (d1772 v h) (neg2 b23) (neg2 b24)
  have b49 : ¬ v 49 := u4x3 h.g2.c431 (neg2 b23) (neg2 b28) (neg2 b44)
  have b13 : ¬ v 13 := u3x1 (d1776 v h) (neg2 b28) (neg2 b23)
  have b11 : v 11 := u3x1 (d1845 v h) b5 b13
  have b48 : v 48 := u4x2 h.g6.c1191 b45 b63 b49
  exact u3x3 (d1793 v h) (neg2 b44) (neg2 b11) (neg2 b48)

theorem d2549 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 54 ∨ v 59 ∨ v 60 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b50 : v 50 := u4x0 h.g6.c1257 b54 b60 b56
  have b51 : v 51 := u4x0 h.g7.c1284 b54 b59 b56
  exact u4x4 h.g3.c568 (neg2 b43) (neg2 b44) (neg2 b50) (neg2 b51)

theorem d2557 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ ¬ v 39 ∨ ¬ v 64 ∨ ¬ v 40 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b90 : ¬ v 90 := u2x0 h.g7.c1421 b66
  have b18 : v 18 := u4x0 (d1911 v h) b90 (neg2 b64) (neg2 b65)
  have b19 : v 19 := u5x0 (d2247 v h) (neg2 b65) (neg2 b44) (neg2 b43) (neg2 b64)
  exact u4x4 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39) (neg2 b40)

theorem d2560 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ ¬ v 48 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b11 : ¬ v 11 := u3x1 (d1793 v h) (neg2 b44) (neg2 b48)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b45 : ¬ v 45 := u2x0 (d2531 v h) (neg2 b75)
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b49 : v 49 := u4x3 h.g6.c1185 b45 b63 b64
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b13 : ¬ v 13 := u3x1 (d1794 v h) (neg2 b44) (neg2 b49)
  have b6 : v 6 := u3x2 (d1857 v h) b14 b64
  have b8 : v 8 := u3x2 (d1872 v h) b14 b12
  have b5 : v 5 := u3x1 (d1839 v h) b13 b64
  have b7 : v 7 := u3x0 (d1854 v h) b11 b13
  exact u4x4 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d2561 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 6 ∨ ¬ v 8 ∨ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b7 : v 7 := u3x0 (d1854 v h) b11 b13
  have b5 : v 5 := u3x0 (d1845 v h) b11 b13
  exact u4x4 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d2562 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 67 ∨ ¬ v 6 ∨ ¬ v 89 ∨ ¬ v 40 ∨ ¬ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b24 : v 24 := u3x2 h.g7.c1415 (neg2 b89) (neg2 b68)
  have b26 : ¬ v 26 := u4x1 h.g2.c412 (neg2 b24) (neg2 b38) (neg2 b40)
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  exact u4x4 h.g4.c854 b22 b26 (neg2 b67) (neg2 b68)

theorem d2564 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ ¬ v 41 ∨ v 68 ∨ ¬ v 89 ∨ ¬ v 38 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b79 : ¬ v 79 := u4x2 h.g7.c1321 b53 b66 b68
  have b55 : v 55 := u4x2 h.g7.c1324 b53 b66 b68
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b52 : ¬ v 52 := u4x2 h.g3.c560 (neg2 b38) (neg2 b41) (neg2 b55)
  exact u3x3 h.g7.c1419 (neg2 b89) (neg2 b80) b52

theorem d2565 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 14 ∨ ¬ v 8 ∨ v 39 ∨ v 11 ∨ v 12 ∨ ¬ v 89 ∨ ¬ v 38 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b66 : ¬ v 66 := u3x0 (d2318 v h) (neg2 b43) (neg2 b44)
  have b63 : ¬ v 63 := u2x0 (d2474 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b41 : v 41 := u4x2 h.g6.c1108 b39 b66 b68
  have b5 : v 5 := u5x3 (d2521 v h) b68 (neg2 b14) b12 (neg2 b75)
  have b7 : v 7 := u3x2 (d1852 v h) b68 b11
  have b53 : v 53 := u6x0 (d2564 v h) (neg2 b41) b68 (neg2 b89) (neg2 b38) (neg2 b75)
  have b56 : ¬ v 56 := u4x3 h.g1.c270 (neg2 b8) (neg2 b14) (neg2 b53)
  have b52 : ¬ v 52 := u4x2 h.g0.c138 (neg2 b5) (neg2 b7) (neg2 b53)
  exact u5x5 (d2004 v h) b52 b56 (neg2 b89) b63 b78

theorem d2567 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 26 ∨ ¬ v 68 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b23 : v 23 := u4x0 h.g4.c881 b26 (neg2 b67) (neg2 b68)
  have b22 : v 22 := u4x0 h.g4.c854 b26 (neg2 b67) (neg2 b68)
  exact u4x4 h.g2.c421 (neg2 b22) (neg2 b23) (neg2 b43) (neg2 b44)

theorem d2568 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 26 ∨ ¬ v 68 ∨ ¬ v 48 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b23 : ¬ v 23 := u4x1 h.g2.c421 (neg2 b22) (neg2 b43) (neg2 b44)
  have b27 : ¬ v 27 := u4x1 h.g2.c425 (neg2 b22) (neg2 b43) (neg2 b48)
  exact u4x4 h.g4.c884 b23 b26 b27 (neg2 b68)

theorem d2571 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 26 ∨ ¬ v 24 ∨ ¬ v 68 ∨ ¬ v 8 ∨ v 13 ∨ v 14 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u3x0 (d1845 v h) b11 b13
  have b6 : ¬ v 6 := u4x1 (d2561 v h) b13 (neg2 b8) b11
  have b23 : ¬ v 23 := u3x0 (d1772 v h) (neg2 b5) (neg2 b24)
  have b59 : ¬ v 59 := u3x1 (d1860 v h) b14 b6
  exact u4x4 h.g4.c878 b23 b26 b59 (neg2 b68)

theorem d2581 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 89 ∨ v 64 ∨ v 63 ∨ ¬ v 14 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  have b35 : ¬ v 35 := u3x1 (d1818 v h) (neg2 b14) (neg2 b29)
  have b69 : ¬ v 69 := u4x1 h.g5.c978 b31 b64 b35
  exact u5x5 (d1998 v h) b31 (neg2 b89) b35 b69 b63

theorem d2584 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 73 ∨ ¬ v 42 ∨ ¬ v 33 ∨ ¬ v 35 ∨ v 75 ∨ v 36 ∨ ¬ v 92 ∨ v 12 ∨ v 11 ∨ ¬ v 7 ∨ v 87 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b40 : ¬ v 40 := u4x2 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b42)
  have b47 : ¬ v 47 := u4x2 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b49)
  exact u12x12 (d2401 v h) b40 (neg2 b49) b47 b11 b12 b36 (neg2 b7) b87 (neg2 b73) b75 (neg2 b42) (neg2 b92)

theorem d2585 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 67 ∨ v 66 ∨ v 64 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b45 : v 45 := u4x0 h.g6.c1185 b63 b64 b49
  have b46 : v 46 := u4x0 h.g6.c1212 b66 b67 b49
  exact u4x4 h.g0.c117 (neg2 b5) (neg2 b7) (neg2 b45) (neg2 b46)

theorem d2586 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 49 ∨ v 75 ∨ v 36 ∨ ¬ v 92 ∨ v 64 ∨ v 63 ∨ v 12 ∨ v 11 ∨ ¬ v 7 ∨ v 87 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b72 : ¬ v 72 := u2x0 (d1876 v h) b36
  have b74 : ¬ v 74 := u4x3 h.g5.c1076 b38 b63 b64
  have b42 : v 42 := u4x3 h.g5.c1077 b38 b63 b64
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  exact u12x12 (d2584 v h) (neg2 b49) (neg2 b73) (neg2 b42) (neg2 b33) (neg2 b35) b75 b36 (neg2 b92) b12 b11 (neg2 b7) b87

theorem d2593 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 73 ∨ v 48 ∨ ¬ v 42 ∨ ¬ v 49 ∨ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : ¬ v 47 := u4x2 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b49)
  have b40 : ¬ v 40 := u4x2 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b42)
  have b44 : v 44 := u4x0 h.g6.c1180 b47 b48 b61
  have b37 : v 37 := u4x0 h.g5.c1069 b40 (neg2 b73) b61
  exact u4x4 h.g3.c536 (neg2 b37) (neg2 b42) (neg2 b44) (neg2 b49)

theorem d2594 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 73 ∨ v 48 ∨ ¬ v 42 ∨ ¬ v 49 ∨ ¬ v 92 ∨ v 69 ∨ v 66 ∨ v 72 ∨ ¬ v 89 ∨ v 61 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b33 : ¬ v 33 := u7x0 (d2593 v h) (neg2 b35) (neg2 b73) b48 (neg2 b42) (neg2 b49) b61
  have b30 : v 30 := u4x0 h.g5.c961 b33 (neg2 b70) b61
  have b40 : v 40 := u10x0 (d2398 v h) (neg2 b89) (neg2 b30) (neg2 b35) (neg2 b5) b66 b72 (neg2 b92) (neg2 b7) b61
  have b44 : ¬ v 44 := u4x2 h.g2.c494 (neg2 b30) (neg2 b35) (neg2 b49)
  have b47 : ¬ v 47 := u4x2 h.g3.c545 (neg2 b40) (neg2 b42) (neg2 b49)
  exact u4x4 h.g6.c1180 b44 b47 b48 b61

theorem d2608 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 49 ∨ v 63 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b46 : v 46 := u4x0 h.g6.c1218 b66 b48 b49
  have b45 : v 45 := u4x0 h.g6.c1191 b63 b48 b49
  exact u4x4 h.g0.c117 (neg2 b5) (neg2 b7) (neg2 b45) (neg2 b46)

theorem d2609 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 34 ∨ v 70 ∨ ¬ v 41 ∨ ¬ v 74 ∨ ¬ v 48 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b37 : ¬ v 37 := u4x0 h.g3.c535 (neg2 b41) (neg2 b44) (neg2 b48)
  have b30 : ¬ v 30 := u4x0 h.g2.c493 (neg2 b34) (neg2 b44) (neg2 b48)
  have b40 : v 40 := u4x1 h.g5.c1067 b37 b59 (neg2 b74)
  have b33 : v 33 := u4x1 (d2290 v h) b30 b70 b59
  exact u4x4 h.g2.c481 (neg2 b33) (neg2 b34) (neg2 b40) (neg2 b41)

theorem d2619 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 42 ∨ ¬ v 48 ∨ ¬ v 35 ∨ ¬ v 49 ∨ ¬ v 92 ∨ v 61 ∨ ¬ v 14 ∨ v 87 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b47 : ¬ v 47 := u4x2 h.g2.c503 (neg2 b33) (neg2 b35) (neg2 b49)
  have b40 : ¬ v 40 := u4x2 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b42)
  exact u9x9 (d2408 v h) (neg2 b48) b87 (neg2 b42) b61 b40 (neg2 b49) b47 (neg2 b14) (neg2 b92)

theorem d2623 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 26 ∨ ¬ v 24 ∨ ¬ v 92 ∨ v 61 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 72 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b37 : ¬ v 37 := u3x0 (d1784 v h) (neg2 b38) (neg2 b5)
  have b39 : ¬ v 39 := u4x3 h.g0.c96 (neg2 b5) (neg2 b7) (neg2 b38)
  have b40 : ¬ v 40 := u4x3 h.g2.c412 (neg2 b24) (neg2 b26) (neg2 b38)
  have b74 : ¬ v 74 := u3x1 h.g8.c1442 (neg2 b92) b39
  have b73 : ¬ v 73 := u4x2 h.g5.c1069 b37 b40 b61
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d2627 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ ¬ v 33 ∨ ¬ v 35 ∨ v 48 ∨ ¬ v 49 ∨ ¬ v 89 ∨ v 61 ∨ v 63 ∨ v 72 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b74 : ¬ v 74 := u3x1 h.g7.c1417 (neg2 b89) b38
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b42 : v 42 := u4x3 h.g5.c1080 b38 b63 (neg2 b73)
  exact u7x7 (d2593 v h) (neg2 b33) (neg2 b35) (neg2 b73) b48 (neg2 b42) (neg2 b49) b61

theorem d2635 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 26 ∨ ¬ v 24 ∨ ¬ v 92 ∨ v 61 ∨ ¬ v 7 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : v 47 := u6x1 (d2378 v h) (neg2 b45) b61 (neg2 b92) (neg2 b7) (neg2 b5)
  exact u4x4 h.g2.c433 (neg2 b24) (neg2 b26) (neg2 b45) (neg2 b47)

theorem d2638 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 24 ∨ v 59 ∨ ¬ v 5 ∨ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b33 : ¬ v 33 := u6x3 (d2088 v h) (neg2 b24) (neg2 b5) b59 b61 (neg2 b31)
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  exact u4x4 h.g5.c958 b30 b33 b59 b61

theorem d2643 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ ¬ v 92 ∨ ¬ v 19 ∨ ¬ v 18 ∨ v 59 ∨ v 61 ∨ ¬ v 7 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b30 : v 30 := u7x0 (d2311 v h) b70 (neg2 b19) (neg2 b18) b61 (neg2 b92) b59
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b32 : ¬ v 32 := u3x1 (d1779 v h) (neg2 b7) (neg2 b30)
  exact u3x3 h.g8.c1441 (neg2 b92) (neg2 b71) b32

end Cached8101.ThreeBackup
