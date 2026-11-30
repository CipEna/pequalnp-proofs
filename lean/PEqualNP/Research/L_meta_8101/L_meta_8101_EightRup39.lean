import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup38

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d19767 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 228 ∨ v 192 ∨ v 122 ∨ ¬ v 2 ∨ ¬ v 156 ∨ ¬ v 76 ∨ ¬ v 26 ∨ v 4 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b44 : ¬ v 44 := u12x5 (d19075 v h) b4 b122 b192 b228 (neg2 b73) (neg2 b156) b78 (neg2 b76) (neg2 b3) (neg2 b70) b18
  have b111 : v 111 := u6x1 (d19449 v h) b107 b110 (neg2 b2) (neg2 b26) b106
  exact u3x3 h.g22.c3181 (neg2 b111) (neg2 b87) b44

theorem d19768 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 235 ∨ v 126 ∨ v 198 ∨ v 19 ∨ v 43 ∨ v 27 ∨ ¬ v 73 ∨ ¬ v 87 ∨ ¬ v 158 ∨ v 81 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  exact u12x12 (d18472 v h) (neg2 b87) b235 b126 b198 (neg2 b158) b43 (neg2 b73) b124 b196 b19 b81 b18

theorem d19769 (v : Nat → Prop) (h : Inputs v) : v 192 ∨ v 122 ∨ ¬ v 2 ∨ ¬ v 156 ∨ ¬ v 76 ∨ ¬ v 42 ∨ ¬ v 158 ∨ v 81 ∨ ¬ v 26 ∨ v 4 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b192 : ¬ v 192 := fun z => rejected (Or.inl z)
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b6 : v 6 := u9x0 (d19765 v h) b194 b122 b43 (neg2 b2) (neg2 b156) (neg2 b26) b74 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b78 : ¬ v 78 := u12x0 (d19768 v h) b235 b126 b198 b19 b43 b27 (neg2 b73) (neg2 b87) (neg2 b158) b81 b18
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b228 : v 228 := u11x1 (d19767 v h) b78 b192 b122 (neg2 b2) (neg2 b156) (neg2 b76) (neg2 b26) b4 b74 b18
  have b111 : v 111 := u6x1 (d19449 v h) b107 b110 (neg2 b2) (neg2 b26) b106
  have b95 : v 95 := u2x1 h.g31.c3938 (neg2 b228)
  have b44 : v 44 := u3x2 h.g22.c3181 (neg2 b111) (neg2 b87)
  have b58 : v 58 := u3x2 h.g25.c3481 (neg2 b156) (neg2 b95)
  have b60 : v 60 := u3x2 h.g22.c3183 (neg2 b111) (neg2 b95)
  exact u4x4 h.g8.c737 (neg2 b42) (neg2 b44) (neg2 b58) (neg2 b60)

theorem d19770 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 59 ∨ v 151 ∨ v 122 ∨ ¬ v 2 ∨ ¬ v 22 ∨ ¬ v 156 ∨ ¬ v 42 ∨ ¬ v 158 ∨ ¬ v 34 ∨ ¬ v 26 ∨ v 189 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b57 : ¬ v 57 := u4x2 h.g5.c481 (neg2 b17) (neg2 b22) (neg2 b62)
  have b11 : ¬ v 11 := u4x1 h.g2.c184 (neg2 b5) (neg2 b59) (neg2 b62)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b96 : v 96 := u5x2 (d13143 v h) b58 b93 (neg2 b156) b101
  have b38 : ¬ v 38 := u11x0 (d19764 v h) b194 b122 (neg2 b2) b12 (neg2 b156) (neg2 b42) (neg2 b34) (neg2 b26) b74 b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3224 (neg2 b96) b57
  have b152 : ¬ v 152 := u3x0 h.g25.c3456 (neg2 b96) b57
  have b153 : v 153 := u4x3 (d19538 v h) b11 b38 b189
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  exact u4x4 (d17160 v h) b86 (neg2 b153) b152 b151

theorem d19771 (v : Nat → Prop) (h : Inputs v) : v 122 ∨ ¬ v 2 ∨ ¬ v 76 ∨ ¬ v 42 ∨ ¬ v 158 ∨ v 71 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : ¬ v 122 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b34 : v 34 := u8x0 (d19763 v h) (neg2 b26) b189 b4 b72 b41 b74 b18
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b77 : ¬ v 77 := u5x1 (d19338 v h) b107 (neg2 b2) (neg2 b26) b106
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b192 : v 192 := u12x0 (d19769 v h) b122 (neg2 b2) (neg2 b156) (neg2 b76) (neg2 b42) (neg2 b158) b81 (neg2 b26) b4 b74 b18
  have b91 : v 91 := u2x1 h.g28.c3706 (neg2 b192)
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b151 : ¬ v 151 := u3x0 h.g25.c3447 (neg2 b91) b49
  have b235 : ¬ v 235 := u5x4 h.g38.c4851 b27 b35 b43 b51
  have b59 : v 59 := u5x4 h.g38.c4852 b27 b35 b43 b51
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b230 : ¬ v 230 := u7x3 (d19377 v h) (neg2 b156) b58 (neg2 b2) (neg2 b26) b74 b18
  have b6 : v 6 := u5x0 h.g37.c4715 b122 b43 b51 b230
  have b62 : ¬ v 62 := u15x0 (d19770 v h) (neg2 b59) b151 b122 (neg2 b2) (neg2 b22) (neg2 b156) (neg2 b42) (neg2 b158) (neg2 b34) (neg2 b26) b189 b41 b74 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b61 : v 61 := u5x1 h.g21.c2890 b58 b62 b71 b72
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b10 : ¬ v 10 := u4x1 h.g4.c351 (neg2 b6) (neg2 b59) (neg2 b61)
  have b78 : ¬ v 78 := u12x0 (d19768 v h) b235 b126 b198 b19 b43 b27 (neg2 b73) (neg2 b87) (neg2 b158) b81 b18
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b80 : v 80 := u8x0 (d18718 v h) b78 (neg2 b6) b27 b43 b77 (neg2 b70) b106
  have b29 : ¬ v 29 := u4x1 h.g6.c542 (neg2 b26) (neg2 b42) (neg2 b45)
  exact u5x5 h.g15.c1735 b27 b29 b74 b75 (neg2 b80)

theorem d19772 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 76 ∨ ¬ v 42 ∨ ¬ v 158 ∨ v 71 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b34 : v 34 := u8x0 (d19763 v h) (neg2 b26) b189 b4 b72 b41 b74 b18
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b122 : v 122 := u13x0 (d19771 v h) (neg2 b2) (neg2 b76) (neg2 b42) (neg2 b158) b71 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b267 : v 267 := u4x1 (d17366 v h) b266 (neg2 b122) b18
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b235 : ¬ v 235 := u5x4 h.g38.c4848 b27 b35 b43 (neg2 b199)
  have b240 : v 240 := u5x4 h.g38.c4847 b27 b35 b43 (neg2 b199)
  have b44 : v 44 := u8x5 (d8994 v h) (neg2 b199) b376 b320 b348 (neg2 b240) b43 b292
  have b50 : v 50 := u5x3 h.g35.c4489 b18 (neg2 b122) (neg2 b158) b235
  have b7 : ¬ v 7 := u4x1 h.g1.c121 (neg2 b2) (neg2 b42) (neg2 b44)
  have b36 : ¬ v 36 := u4x1 h.g7.c625 (neg2 b34) (neg2 b42) (neg2 b44)
  have b52 : ¬ v 52 := u4x3 h.g8.c709 (neg2 b42) (neg2 b44) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  have b153 : v 153 := u4x3 (d19599 v h) b7 b36 b189
  exact u4x4 (d9769 v h) (neg2 b153) (neg2 b240) b52 b49

theorem d19773 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 194 ∨ v 19 ∨ v 261 ∨ v 75 ∨ ¬ v 87 ∨ ¬ v 76 ∨ ¬ v 42 ∨ ¬ v 158 ∨ ¬ v 34 ∨ ¬ v 26 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b125 : ¬ v 125 := u3x0 h.g24.c3280 (neg2 b87) b43
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b6 : v 6 := u12x0 (d18856 v h) b126 b235 b81 b198 b19 (neg2 b73) b125 b197 (neg2 b158) (neg2 b70) b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b77 : ¬ v 77 := u4x2 (d17357 v h) b106 b107 b27
  have b78 : ¬ v 78 := u12x0 (d19768 v h) b235 b126 b198 b19 b43 b27 (neg2 b73) (neg2 b87) (neg2 b158) b81 b18
  have b80 : v 80 := u8x0 (d18718 v h) b78 (neg2 b6) b27 b43 b77 (neg2 b70) b106
  have b29 : v 29 := u5x1 h.g15.c1735 b27 b74 b75 (neg2 b80)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b135 : ¬ v 135 := u3x0 h.g24.c3344 (neg2 b76) b21
  have b208 : ¬ v 208 := u5x3 h.g41.c5335 b21 b37 b45 b235
  have b244 : ¬ v 244 := u5x4 h.g40.c5252 b10 b37 b45 b194
  have b134 : ¬ v 134 := u3x0 h.g24.c3338 (neg2 b87) b45
  have b136 : ¬ v 136 := u5x2 (d17129 v h) b10 (neg2 b70) b135 b134
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d19775 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 197 ∨ v 125 ∨ ¬ v 230 ∨ v 27 ∨ v 126 ∨ v 198 ∨ v 19 ∨ ¬ v 73 ∨ ¬ v 158 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inl z))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  exact u5x5 h.g35.c4457 b18 b127 (neg2 b158) b199 (neg2 b230)

theorem d19776 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ v 19 ∨ ¬ v 11 ∨ v 122 ∨ v 12 ∨ ¬ v 156 ∨ ¬ v 76 ∨ ¬ v 42 ∨ ¬ v 158 ∨ ¬ v 34 ∨ ¬ v 26 ∨ v 4 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : ¬ v 194 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b43 : v 43 := u13x0 (d19773 v h) b194 b19 b261 b75 (neg2 b87) (neg2 b76) (neg2 b42) (neg2 b158) (neg2 b34) (neg2 b26) b74 b18
  have b27 : ¬ v 27 := u4x1 h.g6.c540 (neg2 b26) (neg2 b42) (neg2 b43)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b77 : ¬ v 77 := u4x2 (d17357 v h) b106 b107 b27
  have b230 : v 230 := u5x4 h.g41.c5522 b12 b122 b46 b194
  have b62 : v 62 := u5x4 h.g41.c5524 b12 b122 b46 b194
  have b228 : v 228 := u6x4 (d16903 v h) b4 (neg2 b70) b226 (neg2 b230) b229
  have b59 : ¬ v 59 := u4x2 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b62)
  have b95 : v 95 := u2x1 h.g31.c3938 (neg2 b228)
  have b125 : ¬ v 125 := u3x0 h.g24.c3282 (neg2 b95) b59
  have b58 : v 58 := u3x2 h.g25.c3481 (neg2 b156) (neg2 b95)
  have b197 : ¬ v 197 := u3x0 h.g29.c3746 (neg2 b95) b59
  have b78 : ¬ v 78 := u11x0 (d19775 v h) b197 b125 (neg2 b230) b27 b126 b198 b19 (neg2 b73) (neg2 b158) b18
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b44 : v 44 := u3x2 h.g22.c3181 (neg2 b111) (neg2 b87)
  have b60 : v 60 := u3x2 h.g22.c3183 (neg2 b111) (neg2 b95)
  exact u4x4 h.g8.c737 (neg2 b42) (neg2 b44) (neg2 b58) (neg2 b60)

theorem d19777 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 42 ∨ ¬ v 158 ∨ v 71 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b34 : v 34 := u8x0 (d19763 v h) (neg2 b26) b189 b4 b72 b41 b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b2 : ¬ v 2 := u12x0 (d19772 v h) (neg2 b76) (neg2 b42) (neg2 b158) b71 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b19 : ¬ v 19 := u4x2 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b22)
  have b194 : v 194 := u14x0 (d19776 v h) b19 (neg2 b11) b122 b12 (neg2 b156) (neg2 b76) (neg2 b42) (neg2 b158) (neg2 b34) (neg2 b26) b4 b74 b18
  have b267 : ¬ v 267 := u3x0 h.g45.c6481 (neg2 b194) b18
  have b367 : ¬ v 367 := u3x0 h.g54.c7309 (neg2 b194) b18
  have b283 : ¬ v 283 := u3x0 h.g46.c6613 (neg2 b194) b18
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b127 : v 127 := u3x0 (d17361 v h) b266 b267
  have b281 : ¬ v 281 := u3x0 h.g46.c6598 (neg2 b127) b19
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b256 : v 256 := u5x0 (d17069 v h) b367 b365 (neg2 b76) b366
  have b24 : v 24 := u6x1 (d16924 v h) (neg2 b256) (neg2 b73) b282 b283 b281
  have b15 : v 15 := u4x3 (d16909 v h) b274 b275 (neg2 b256)
  exact u4x4 h.g0.c55 (neg2 b11) (neg2 b15) (neg2 b22) (neg2 b24)

theorem d19778 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 43 ∨ v 27 ∨ v 76 ∨ ¬ v 42 ∨ ¬ v 158 ∨ ¬ v 26 ∨ v 72 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b261 : v 261 := u13x1 (d18669 v h) b5 b72 (neg2 b75) (neg2 b158) (neg2 b26) (neg2 b2) b27 (neg2 b25) b74 b76 (neg2 b3) b18
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  exact u2x2 (d12724 v h) (neg2 b267) (neg2 b261)

theorem d19779 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 30 ∨ v 35 ∨ v 27 ∨ v 76 ∨ ¬ v 34 ∨ ¬ v 26 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : v 29 := u5x1 h.g15.c1752 b27 b30 b75 b76
  have b37 : v 37 := u5x1 h.g16.c1978 b35 b74 b75 b76
  exact u4x4 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34) (neg2 b37)

theorem d19780 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 116 ∨ v 156 ∨ v 2 ∨ ¬ v 42 ∨ v 33 ∨ ¬ v 34 ∨ ¬ v 26 ∨ v 41 ∨ ¬ v 3 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b115 : ¬ v 115 := u10x0 (d19190 v h) b33 b156 b41 (neg2 b29) (neg2 b34) b2 (neg2 b26) (neg2 b3) b101
  exact u10x10 (d19191 v h) (neg2 b42) b115 b33 b156 b116 b41 (neg2 b29) (neg2 b34) b2 (neg2 b26)

theorem d19781 (v : Nat → Prop) (h : Inputs v) : v 156 ∨ v 2 ∨ v 27 ∨ v 76 ∨ ¬ v 42 ∨ ¬ v 158 ∨ v 33 ∨ ¬ v 34 ∨ ¬ v 26 ∨ v 4 ∨ v 41 ∨ ¬ v 3 ∨ v 101 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : ¬ v 156 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b29 : ¬ v 29 := u11x0 (d19780 v h) b116 b156 b2 (neg2 b42) b33 (neg2 b34) (neg2 b26) b41 (neg2 b3) b101
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  have b47 : ¬ v 47 := u4x3 h.g6.c544 (neg2 b26) (neg2 b31) (neg2 b42)
  have b37 : v 37 := u5x1 h.g15.c1822 b33 b66 b39 b68
  have b45 : v 45 := u5x1 h.g17.c2147 b41 b66 b47 b68
  exact u4x4 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b42) (neg2 b45)

theorem d19782 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 158 ∨ v 71 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b34 : v 34 := u8x0 (d19763 v h) (neg2 b26) b189 b4 b72 b41 b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b76 : ¬ v 76 := u11x0 (d19777 v h) (neg2 b42) (neg2 b158) b71 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b27 : ¬ v 27 := u7x0 (d18526 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b43 : v 43 := u7x0 (d18662 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b35 : ¬ v 35 := u4x1 h.g7.c624 (neg2 b34) (neg2 b42) (neg2 b43)
  have b2 : ¬ v 2 := u10x0 (d19778 v h) (neg2 b43) b27 b76 (neg2 b42) (neg2 b158) (neg2 b26) b72 b74 b18
  have b156 : v 156 := u14x0 (d19781 v h) b2 b27 b76 (neg2 b42) (neg2 b158) b33 (neg2 b34) (neg2 b26) b4 b41 (neg2 b3) b101 b74
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b29 : v 29 := u5x1 h.g15.c1734 b27 b74 b75 b76
  have b37 : v 37 := u5x1 h.g16.c1978 b35 b74 b75 b76
  exact u4x4 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34) (neg2 b37)

theorem d19783 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 196 ∨ v 124 ∨ ¬ v 2 ∨ v 194 ∨ v 122 ∨ ¬ v 156 ∨ ¬ v 76 ∨ v 42 ∨ ¬ v 26 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b6 : v 6 := u9x0 (d19765 v h) b194 b122 b43 (neg2 b2) (neg2 b156) (neg2 b26) b74 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  exact u13x13 (d18414 v h) (neg2 b87) b42 b126 b234 b198 b43 (neg2 b73) (neg2 b26) b124 b196 b19 (neg2 b25) b18

theorem d19784 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 110 ∨ ¬ v 8 ∨ v 6 ∨ ¬ v 2 ∨ v 12 ∨ v 115 ∨ v 75 ∨ ¬ v 34 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b16 : v 16 := u5x4 h.g11.c1185 b6 b10 b12 b75
  have b84 : ¬ v 84 := u6x1 (d19253 v h) b75 b37 (neg2 b34) (neg2 b2) b74
  have b40 : v 40 := u5x4 h.g16.c1980 b35 b37 b74 b75
  have b36 : ¬ v 36 := u4x2 h.g3.c274 (neg2 b8) (neg2 b16) (neg2 b40)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b82 : ¬ v 82 := u3x1 h.g22.c3172 (neg2 b110) b36
  exact u3x3 (d17104 v h) b82 b116 b115

theorem d19785 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 126 ∨ v 11 ∨ ¬ v 43 ∨ v 124 ∨ ¬ v 2 ∨ v 261 ∨ v 115 ∨ v 75 ∨ ¬ v 76 ∨ v 42 ∨ v 71 ∨ ¬ v 34 ∨ ¬ v 26 ∨ v 189 ∨ v 72 ∨ v 85 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b77 : ¬ v 77 := u5x1 (d19338 v h) b107 (neg2 b2) (neg2 b26) b106
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b69 : ¬ v 69 := u4x3 (d17356 v h) b106 b107 b6
  have b59 : ¬ v 59 := u7x0 (d10877 v h) (neg2 b2) b72 b71 (neg2 b43) (neg2 b5) b69
  have b51 : ¬ v 51 := u7x0 (d10878 v h) (neg2 b2) b72 b71 (neg2 b43) (neg2 b5) b69
  have b168 : v 168 := u5x2 h.g38.c4834 b27 b35 b51 b59
  have b8 : v 8 := u3x1 (d12732 v h) b261 (neg2 b168)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b167 : ¬ v 167 := u3x0 h.g26.c3551 (neg2 b76) b20
  have b166 : v 166 := u5x4 (d17176 v h) b85 (neg2 b168) b167 b165
  have b79 : ¬ v 79 := u3x1 h.g26.c3544 (neg2 b166) b28
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u6x2 (d19449 v h) b107 b111 (neg2 b2) (neg2 b26) b106
  have b29 : ¬ v 29 := u13x0 (d19784 v h) (neg2 b110) (neg2 b8) b6 (neg2 b2) b12 b115 b75 (neg2 b34) (neg2 b26) (neg2 b3) (neg2 b25) b74
  have b32 : v 32 := u5x4 h.g15.c1754 b27 b29 b30 b75
  have b80 : ¬ v 80 := u5x4 h.g15.c1753 b27 b29 b30 b75
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b40 : ¬ v 40 := u4x3 h.g6.c517 (neg2 b26) (neg2 b32) (neg2 b34)
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b57 : ¬ v 57 := u7x0 (d19142 v h) (neg2 b8) b80 b79 (neg2 b17) (neg2 b3) b77
  have b153 : v 153 := u4x3 (d19517 v h) b15 b40 b189
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b199 : ¬ v 199 := u4x3 (d13273 v h) b59 (neg2 b153) b57
  have b83 : ¬ v 83 := u3x1 h.g26.c3545 (neg2 b166) b36
  have b127 : v 127 := u8x5 (d15897 v h) b199 b44 (neg2 b7) (neg2 b2) b42 b20 b18
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  exact u5x5 (d17113 v h) b81 (neg2 b127) b124 b125 b126

theorem d19786 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 6 ∨ v 11 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 30 ∨ v 115 ∨ v 75 ∨ v 182 ∨ v 33 ∨ ¬ v 34 ∨ ¬ v 26 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b84 : ¬ v 84 := u6x1 (d19253 v h) b75 b37 (neg2 b34) (neg2 b2) b74
  have b40 : v 40 := u5x4 h.g16.c1980 b35 b37 b74 b75
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b15 : ¬ v 15 := u4x1 h.g1.c97 (neg2 b2) (neg2 b34) (neg2 b40)
  have b32 : ¬ v 32 := u4x1 h.g6.c517 (neg2 b26) (neg2 b34) (neg2 b40)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b68 : v 68 := u5x4 h.g15.c1825 b33 b37 (neg2 b82) b67
  have b175 : ¬ v 175 := u3x0 h.g27.c3599 (neg2 b68) b11
  have b247 : ¬ v 247 := u3x0 h.g32.c4063 (neg2 b68) b11
  have b211 : ¬ v 211 := u3x0 h.g30.c3831 (neg2 b68) b11
  have b79 : ¬ v 79 := u6x0 (d7684 v h) b211 b247 b175 b30 b11
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b7 : v 7 := u4x1 (d7918 v h) b79 b15 b11
  have b110 : v 110 := u6x2 (d19449 v h) b107 b111 (neg2 b2) (neg2 b26) b106
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  exact u3x3 h.g22.c3170 (neg2 b110) (neg2 b70) b8

theorem d19787 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 115 ∨ ¬ v 156 ∨ ¬ v 76 ∨ v 42 ∨ v 71 ∨ ¬ v 34 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 85 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b78 : v 78 := u11x0 (d19767 v h) b228 b192 b122 (neg2 b2) (neg2 b156) (neg2 b76) (neg2 b26) b4 b74 b18
  have b77 : ¬ v 77 := u5x1 (d19338 v h) b107 (neg2 b2) (neg2 b26) b106
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b43 : v 43 := u12x0 (d19783 v h) b196 b124 (neg2 b2) b194 b122 (neg2 b156) (neg2 b76) b42 (neg2 b26) b74 b18
  have b19 : ¬ v 19 := u4x0 h.g5.c436 (neg2 b22) (neg2 b43) (neg2 b46)
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b6 : v 6 := u19x0 (d19785 v h) b126 b11 (neg2 b43) b124 (neg2 b2) b261 b115 b75 (neg2 b76) b42 b71 (neg2 b34) (neg2 b26) b189 b72 b85 b74 b18
  have b37 : v 37 := u14x0 (d19786 v h) (neg2 b6) b11 (neg2 b78) (neg2 b2) b30 b115 b75 b182 b33 (neg2 b34) (neg2 b26) (neg2 b70) b74
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b80 : ¬ v 80 := u5x4 h.g15.c1753 b27 b29 b30 b75
  have b79 : v 79 := u7x0 (d18720 v h) b80 (neg2 b5) (neg2 b6) b27 b77 (neg2 b70)
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  exact u8x8 (d15844 v h) b42 b234 b199 (neg2 b26) b18 b127 b233 (neg2 b25)

theorem d19788 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 158 ∨ v 71 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b42 : ¬ v 42 := u10x0 (d19782 v h) (neg2 b158) b71 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b34 : v 34 := u8x0 (d19763 v h) (neg2 b26) b189 b4 b72 b41 b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b2 : ¬ v 2 := u14x0 (d19787 v h) b115 (neg2 b156) (neg2 b76) b42 b71 (neg2 b34) (neg2 b26) b189 b4 b72 b85 b74 b18
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b19 : ¬ v 19 := u4x2 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b22)
  have b43 : ¬ v 43 := u4x2 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b46)
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b6 : v 6 := u5x0 h.g36.c4709 b122 b43 b194 b230
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u12x0 (d19768 v h) b235 b126 b198 b19 b43 b27 (neg2 b73) (neg2 b87) (neg2 b158) b81 b18
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b44 : ¬ v 44 := u12x5 (d19075 v h) b4 b122 b192 b228 (neg2 b73) (neg2 b156) b78 (neg2 b76) (neg2 b3) (neg2 b70) b18
  have b111 : v 111 := u5x1 (d16165 v h) b107 b27 b110 b106
  exact u3x3 h.g22.c3181 (neg2 b111) (neg2 b87) b44

theorem d19789 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 125 ∨ v 233 ∨ v 197 ∨ v 11 ∨ v 19 ∨ v 176 ∨ v 23 ∨ ¬ v 73 ∨ v 35 ∨ v 261 ∨ ¬ v 157 ∨ v 274 ∨ v 27 ∨ v 76 ∨ v 266 ∨ ¬ v 34 ∨ ¬ v 26 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inl z))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b21 : ¬ v 21 := u8x0 (d18661 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b17) (neg2 b3)
  have b267 : ¬ v 267 := u7x0 (d18429 v h) b11 b176 b274 b21 b6 (neg2 b70)
  have b127 : v 127 := u3x0 (d17361 v h) b266 b267
  have b126 : v 126 := u5x4 (d17113 v h) b81 (neg2 b127) b124 b125
  have b84 : v 84 := u2x1 h.g24.c3283 (neg2 b126)
  have b198 : ¬ v 198 := u3x2 (d12328 v h) (neg2 b126) (neg2 b157)
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b29 : ¬ v 29 := u7x2 (d16845 v h) b235 b163 b199 (neg2 b26) (neg2 b34) (neg2 b25)
  have b39 : v 39 := u5x1 h.g43.c5964 b23 b163 b199 b235
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  exact u4x4 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34) (neg2 b39)

theorem d19790 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 6 ∨ v 194 ∨ v 230 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 43 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  exact u5x5 h.g39.c5007 b8 b36 b44 b194 b230

theorem d19791 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 6 ∨ v 194 ∨ v 230 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 43 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b40 : ¬ v 40 := u4x3 h.g1.c97 (neg2 b2) (neg2 b15) (neg2 b34)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b48 : ¬ v 48 := u4x3 h.g1.c130 (neg2 b5) (neg2 b15) (neg2 b43)
  exact u5x5 h.g44.c6226 b16 b40 b48 b194 b230

theorem d19792 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 5 ∨ v 122 ∨ v 193 ∨ v 229 ∨ ¬ v 157 ∨ v 274 ∨ ¬ v 2 ∨ ¬ v 43 ∨ v 27 ∨ v 76 ∨ v 266 ∨ v 71 ∨ ¬ v 34 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b23 : ¬ v 23 := u13x4 (d19037 v h) b4 b122 b192 b228 b190 b226 (neg2 b22) b193 b229 (neg2 b17) (neg2 b3) (neg2 b70)
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b176 : ¬ v 176 := u5x2 h.g41.c5513 b12 b122 b194 b230
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b19 : ¬ v 19 := u4x0 h.g5.c436 (neg2 b22) (neg2 b43) (neg2 b46)
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b6 : v 6 := u23x0 (d19789 v h) b125 b233 b197 b11 b19 b176 b23 (neg2 b73) b35 b261 (neg2 b157) b274 b27 b76 b266 (neg2 b34) (neg2 b26) (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70) b74
  have b7 : ¬ v 7 := u8x0 (d19790 v h) (neg2 b6) b194 b230 (neg2 b5) (neg2 b2) (neg2 b43) (neg2 b34)
  have b15 : ¬ v 15 := u8x0 (d19791 v h) (neg2 b6) b194 b230 (neg2 b5) (neg2 b2) (neg2 b43) (neg2 b34)
  have b13 : v 13 := u4x1 (d7924 v h) b11 b7 b15
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b47 : ¬ v 47 := u4x3 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b43)
  exact u5x5 h.g43.c5901 b14 b39 b47 b194 b230

theorem d19793 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 76 ∨ v 42 ∨ ¬ v 158 ∨ v 71 ∨ ¬ v 34 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 154 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b43 : v 43 := u7x0 (d18662 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b27 : ¬ v 27 := u7x0 (d18526 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : v 153 := u7x6 (d19359 v h) b76 (neg2 b2) (neg2 b26) b74 (neg2 b34) b189
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b5 : v 5 := u13x0 (d18669 v h) b261 b72 (neg2 b75) (neg2 b158) (neg2 b26) (neg2 b2) b27 (neg2 b25) b74 b76 (neg2 b3) b18
  have b73 : ¬ v 73 := u19x0 (d19792 v h) (neg2 b5) b122 b193 b229 (neg2 b157) b274 (neg2 b2) (neg2 b43) b27 b76 b266 b71 (neg2 b34) (neg2 b26) b4 b72 b74 b18
  have b6 : v 6 := u7x1 (d18630 v h) b73 b27 (neg2 b25) b74 b76 (neg2 b3)
  exact u17x17 (d18670 v h) b73 b178 b193 b122 (neg2 b157) b192 (neg2 b158) (neg2 b26) (neg2 b2) (neg2 b6) (neg2 b43) b27 (neg2 b25) b101 b74 b76 (neg2 b3)

theorem d19794 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 35 ∨ v 37 ∨ ¬ v 6 ∨ v 46 ∨ ¬ v 69 ∨ ¬ v 5 ∨ v 2 ∨ ¬ v 43 ∨ v 42 ∨ v 33 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b40 : v 40 := u5x4 h.g15.c1818 b33 b37 b66 b67
  have b68 : v 68 := u5x4 h.g15.c1816 b33 b37 b66 b67
  have b15 : ¬ v 15 := u4x1 h.g1.c102 (neg2 b5) (neg2 b35) (neg2 b40)
  have b48 : ¬ v 48 := u4x3 h.g7.c634 (neg2 b35) (neg2 b40) (neg2 b43)
  have b16 : ¬ v 16 := u4x1 h.g3.c270 (neg2 b6) (neg2 b35) (neg2 b40)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b255 : ¬ v 255 := u3x0 h.g33.c4118 (neg2 b87) b48
  have b220 : ¬ v 220 := u7x3 (d14388 v h) b42 b46 b48 b16 b2 (neg2 b68)
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b256 : ¬ v 256 := u5x2 (d17317 v h) b16 (neg2 b69) b254 b255
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d19795 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 69 ∨ ¬ v 5 ∨ ¬ v 11 ∨ v 2 ∨ ¬ v 43 ∨ v 27 ∨ v 76 ∨ v 42 ∨ ¬ v 158 ∨ ¬ v 34 ∨ ¬ v 26 ∨ v 4 ∨ v 154 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b6 : v 6 := u7x1 (d18643 v h) b75 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b29 : v 29 := u5x1 h.g15.c1734 b27 b74 b75 b76
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b35 : v 35 := u5x0 h.g16.c1978 b37 b74 b75 b76
  have b156 : ¬ v 156 := u12x0 (d19794 v h) (neg2 b35) b37 (neg2 b6) b46 (neg2 b69) (neg2 b5) b2 (neg2 b43) b42 b33 (neg2 b70)
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b67 : v 67 := u5x3 h.g15.c1816 b33 b37 b66 b68
  exact u11x11 (d18428 v h) (neg2 b67) b12 b229 b193 (neg2 b43) b2 b190 b226 (neg2 b5) b4 (neg2 b70)

theorem d19796 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 71 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b34 : v 34 := u8x0 (d19763 v h) (neg2 b26) b189 b4 b72 b41 b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b42 : ¬ v 42 := u10x0 (d19782 v h) (neg2 b158) b71 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b76 : ¬ v 76 := u10x0 (d19788 v h) (neg2 b158) b71 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b27 : ¬ v 27 := u7x0 (d18526 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b43 : v 43 := u7x0 (d18662 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b2 : ¬ v 2 := u13x0 (d19793 v h) b76 b42 (neg2 b158) b71 (neg2 b34) (neg2 b26) b189 b4 b72 b154 b74 b18
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b5 : v 5 := u10x0 (d18568 v h) b42 (neg2 b34) b2 b4 (neg2 b26) (neg2 b25) b106 b33 b18
  have b69 : v 69 := u7x6 (d15736 v h) b71 b2 (neg2 b5) b42 (neg2 b43) b72
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b75 : v 75 := u18x0 (d19795 v h) (neg2 b69) (neg2 b5) (neg2 b11) b2 (neg2 b43) b27 b76 b42 (neg2 b158) (neg2 b34) (neg2 b26) b4 b154 (neg2 b3) (neg2 b25) (neg2 b70) b74
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b12 : v 12 := u5x0 h.g41.c5522 b122 b46 b194 b230
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b6 : ¬ v 6 := u4x2 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b12)
  have b73 : ¬ v 73 := u5x1 h.g12.c1400 b18 b22 b71 b72
  exact u7x7 (d18630 v h) b73 b6 b27 (neg2 b25) b74 b76 (neg2 b3)

theorem d19799 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 42 ∨ v 27 ∨ v 35 ∨ v 75 ∨ v 30 ∨ ¬ v 34 ∨ ¬ v 26 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b37 : ¬ v 37 := u4x1 h.g7.c626 (neg2 b34) (neg2 b42) (neg2 b45)
  have b29 : ¬ v 29 := u4x1 h.g6.c542 (neg2 b26) (neg2 b42) (neg2 b45)
  have b40 : v 40 := u5x4 h.g16.c1980 b35 b37 b74 b75
  have b32 : v 32 := u5x4 h.g15.c1754 b27 b29 b30 b75
  exact u4x4 h.g6.c517 (neg2 b26) (neg2 b32) (neg2 b34) (neg2 b40)

theorem d19800 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 75 ∨ v 30 ∨ ¬ v 2 ∨ ¬ v 34 ∨ ¬ v 26 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b45 : ¬ v 45 := u9x0 (d19799 v h) (neg2 b42) b27 b35 b75 b30 (neg2 b34) (neg2 b26) b74
  have b48 : v 48 := u5x4 h.g18.c2305 b43 b45 b74 b75
  have b32 : ¬ v 32 := u4x1 h.g6.c545 (neg2 b26) (neg2 b42) (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g7.c629 (neg2 b34) (neg2 b42) (neg2 b48)
  have b29 : v 29 := u5x1 h.g15.c1754 b27 b30 b75 b32
  have b37 : v 37 := u5x1 h.g16.c1980 b35 b74 b75 b40
  exact u4x4 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34) (neg2 b37)

theorem d19801 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 22 ∨ v 158 ∨ v 71 ∨ ¬ v 34 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b75 : ¬ v 75 := u3x1 h.g23.c3245 (neg2 b120) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b42 : ¬ v 42 := u7x0 (d19800 v h) b75 b30 (neg2 b2) (neg2 b34) (neg2 b26) b74
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b87 : ¬ v 87 := u3x1 h.g23.c3247 (neg2 b120) b42
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b162 : v 162 := u5x3 (d17169 v h) b85 (neg2 b163) b161 b160
  have b19 : v 19 := u3x2 h.g26.c3518 (neg2 b162) (neg2 b76)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b69 : ¬ v 69 := u4x3 (d17356 v h) b106 b107 b6
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b43 : ¬ v 43 := u4x2 h.g5.c436 (neg2 b19) (neg2 b22) (neg2 b46)
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b235 : v 235 := u12x1 (d18371 v h) b42 (neg2 b163) b35 b127 b376 b348 b320 b85 b43 b6 b18
  have b199 : v 199 := u8x2 (d15844 v h) b42 b234 (neg2 b26) b18 b127 b233 (neg2 b25)
  exact u5x5 h.g37.c4749 b6 b35 b158 (neg2 b199) (neg2 b235)

theorem d19802 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 163 ∨ ¬ v 2 ∨ ¬ v 34 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b35 : ¬ v 35 := u4x1 h.g7.c624 (neg2 b34) (neg2 b42) (neg2 b43)
  exact u4x4 (d19527 v h) b5 b35 b189 (neg2 b163)

theorem d19803 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b34 : v 34 := u8x0 (d19763 v h) (neg2 b26) b189 b4 b72 b41 b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b158 : ¬ v 158 := u9x0 (d19796 v h) b71 (neg2 b26) b189 b4 b72 b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b73 : v 73 := u9x0 (d19723 v h) b158 (neg2 b2) b33 (neg2 b26) b189 b4 b74 b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b76 : ¬ v 76 := u11x0 (d19801 v h) (neg2 b22) b158 b71 (neg2 b34) (neg2 b26) b4 b72 b41 b74 b18
  have b6 : ¬ v 6 := u10x3 (d18667 v h) b158 (neg2 b26) (neg2 b2) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b27 : ¬ v 27 := u7x0 (d18526 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b43 : v 43 := u7x0 (d18662 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b21 : ¬ v 21 := u8x0 (d18661 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b17) (neg2 b3)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b42 : ¬ v 42 := u6x0 (d19802 v h) (neg2 b43) (neg2 b163) (neg2 b2) (neg2 b34) b189
  have b161 : v 161 := u10x3 (d18441 v h) (neg2 b261) b85 b42 b120 b4 b160 (neg2 b70) b118 b18
  have b19 : v 19 := u3x2 h.g26.c3510 (neg2 b161) (neg2 b75)
  have b46 : ¬ v 46 := u4x3 h.g5.c436 (neg2 b19) (neg2 b22) (neg2 b43)
  have b69 : v 69 := u5x1 h.g17.c2186 b42 b46 b71 b72
  have b14 : v 14 := u5x3 h.g11.c1144 b6 (neg2 b69) b74 b76
  have b199 : v 199 := u12x0 (d15901 v h) b74 (neg2 b70) b42 b127 b27 b4 b18 (neg2 b69) (neg2 b25) b118 b6
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b279 : ¬ v 279 := u3x0 h.g46.c6581 (neg2 b199) b6
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b308 : v 308 := u6x2 (d16965 v h) b6 (neg2 b163) b305 b307 (neg2 b70)
  have b280 : v 280 := u5x4 (d16915 v h) b172 b279 (neg2 b69) b277
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b244 : ¬ v 244 := u3x1 h.g48.c6823 (neg2 b308) b10
  exact u2x2 h.g46.c6586 (neg2 b280) b244

theorem d19804 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 2 ∨ ¬ v 71 ∨ v 33 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 154 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b158 : v 158 := u10x1 (d19754 v h) b33 (neg2 b42) (neg2 b71) (neg2 b2) (neg2 b26) b189 b4 b74 b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b27 : ¬ v 27 := u7x0 (d18526 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b43 : v 43 := u7x0 (d18662 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  exact u10x10 (d19778 v h) (neg2 b2) (neg2 b43) b27 b76 (neg2 b42) (neg2 b158) (neg2 b26) b72 b74 b18

theorem d19805 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 120 ∨ v 156 ∨ v 118 ∨ v 4 ∨ v 154 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  exact u2x2 (d12718 v h) b261 b158

theorem d19806 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 274 ∨ v 42 ∨ ¬ v 2 ∨ ¬ v 43 ∨ v 27 ∨ ¬ v 71 ∨ ¬ v 34 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 154 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b76 : ¬ v 76 := u8x0 (d19805 v h) b120 b156 b118 b4 b154 (neg2 b70) b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b73 : v 73 := u17x0 (d19758 v h) b122 (neg2 b43) b27 b193 b76 (neg2 b157) (neg2 b158) b178 b192 (neg2 b71) (neg2 b2) (neg2 b26) (neg2 b3) (neg2 b25) b101 b74
  have b5 : v 5 := u13x0 (d18669 v h) b261 b72 (neg2 b75) (neg2 b158) (neg2 b26) (neg2 b2) b27 (neg2 b25) b74 b76 (neg2 b3) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b23 : ¬ v 23 := u13x4 (d19037 v h) b4 b122 b192 b228 b190 b226 (neg2 b22) b193 b229 (neg2 b17) (neg2 b3) (neg2 b70)
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b176 : ¬ v 176 := u5x2 h.g41.c5513 b12 b122 b194 b230
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b19 : ¬ v 19 := u4x0 h.g5.c436 (neg2 b22) (neg2 b43) (neg2 b46)
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b6 : v 6 := u23x0 (d19789 v h) b125 b233 b197 b11 b19 b176 b23 (neg2 b73) b35 b261 (neg2 b157) b274 b27 b76 b266 (neg2 b34) (neg2 b26) (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70) b74
  have b7 : ¬ v 7 := u8x0 (d19790 v h) (neg2 b6) b194 b230 (neg2 b5) (neg2 b2) (neg2 b43) (neg2 b34)
  have b15 : ¬ v 15 := u8x0 (d19791 v h) (neg2 b6) b194 b230 (neg2 b5) (neg2 b2) (neg2 b43) (neg2 b34)
  have b13 : v 13 := u4x1 (d7924 v h) b11 b7 b15
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b47 : ¬ v 47 := u4x3 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b43)
  exact u5x5 h.g43.c5901 b14 b39 b47 b194 b230

theorem d19807 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 71 ∨ ¬ v 34 ∨ ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 85 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b76 : ¬ v 76 := u8x0 (d19805 v h) b120 b156 b118 b4 b154 (neg2 b70) b18
  have b43 : v 43 := u7x0 (d18662 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b27 : ¬ v 27 := u7x0 (d18526 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b42 : ¬ v 42 := u11x0 (d19804 v h) (neg2 b2) (neg2 b71) b33 (neg2 b26) b189 b4 b72 b154 b74 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b153 : v 153 := u7x6 (d19359 v h) b76 (neg2 b2) (neg2 b26) b74 (neg2 b34) b189
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b158 : ¬ v 158 := u14x0 (d19806 v h) b274 b42 (neg2 b2) (neg2 b43) b27 (neg2 b71) (neg2 b34) (neg2 b26) b4 b72 b154 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b6 : ¬ v 6 := u10x3 (d18667 v h) b158 (neg2 b26) (neg2 b2) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b161 : v 161 := u10x3 (d18441 v h) (neg2 b261) b85 b42 b120 b4 b160 (neg2 b70) b118 b18
  exact u3x3 h.g26.c3509 (neg2 b161) (neg2 b71) b6

theorem d19808 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 193 ∨ v 229 ∨ ¬ v 5 ∨ v 68 ∨ v 2 ∨ ¬ v 43 ∨ v 27 ∨ v 76 ∨ ¬ v 34 ∨ ¬ v 26 ∨ v 4 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b6 : v 6 := u7x1 (d18643 v h) b75 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b29 : v 29 := u5x1 h.g15.c1734 b27 b74 b75 b76
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b67 : v 67 := u5x3 h.g15.c1816 b33 b37 b66 b68
  have b11 : v 11 := u4x2 (d13487 v h) (neg2 b67) b4 b2
  have b12 : v 12 := u11x1 (d18428 v h) (neg2 b67) b229 b193 (neg2 b43) b2 b190 b226 (neg2 b5) b4 (neg2 b70)
  exact u4x4 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6) (neg2 b12)

theorem d19809 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 194 ∨ v 230 ∨ v 193 ∨ v 229 ∨ ¬ v 5 ∨ v 68 ∨ v 2 ∨ ¬ v 43 ∨ v 27 ∨ v 76 ∨ ¬ v 34 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b67 : ¬ v 67 := u11x0 (d18428 v h) b12 b229 b193 (neg2 b43) b2 b190 b226 (neg2 b5) b4 (neg2 b70)
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b47 : ¬ v 47 := u4x3 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b43)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  exact u5x5 h.g43.c5901 b14 b39 b47 b194 b230

theorem d19810 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b34 : v 34 := u8x0 (d19763 v h) (neg2 b26) b189 b4 b72 b41 b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b71 : v 71 := u8x0 (d19803 v h) (neg2 b26) b189 b4 b72 b41 b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b76 : ¬ v 76 := u8x0 (d19805 v h) b120 b156 b118 b4 b154 (neg2 b70) b18
  have b27 : ¬ v 27 := u7x0 (d18526 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b43 : v 43 := u7x0 (d18662 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b2 : ¬ v 2 := u10x0 (d19807 v h) (neg2 b71) (neg2 b34) (neg2 b26) b189 b4 b72 b85 b74 b18
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b42 : ¬ v 42 := u14x4 (d19781 v h) b156 b2 b27 b76 (neg2 b158) b33 (neg2 b34) (neg2 b26) b4 b41 (neg2 b3) b101 b74
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b5 : v 5 := u10x0 (d18568 v h) b42 (neg2 b34) b2 b4 (neg2 b26) (neg2 b25) b106 b33 b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b75 : v 75 := u16x0 (d19808 v h) b193 b229 (neg2 b5) b68 b2 (neg2 b43) b27 b76 (neg2 b34) (neg2 b26) b4 (neg2 b3) (neg2 b25) (neg2 b70) b74
  have b12 : v 12 := u19x0 (d19809 v h) b194 b230 b193 b229 (neg2 b5) b68 b2 (neg2 b43) b27 b76 (neg2 b34) (neg2 b26) b4 b72 (neg2 b3) (neg2 b25) (neg2 b70) b74
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b69 : v 69 := u5x1 h.g12.c1376 b18 b22 (neg2 b75) b72
  have b73 : ¬ v 73 := u5x1 h.g12.c1403 b18 b22 (neg2 b75) b72
  have b6 : v 6 := u5x0 h.g11.c1141 (neg2 b69) b74 (neg2 b71) b76
  have b49 : ¬ v 49 := u7x0 (d11908 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b67 : v 67 := u11x0 (d18463 v h) b68 (neg2 b88) b41 (neg2 b43) b66 b49 b73 b74 b33 b76
  exact u4x4 (d13487 v h) (neg2 b67) b4 b11 b2

theorem d19811 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 71 ∨ v 43 ∨ v 26 ∨ v 72 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b77 : v 77 := u5x4 (d18740 v h) (neg2 b156) b110 b26 b43
  have b107 : ¬ v 107 := u3x0 h.g22.c3148 (neg2 b87) b43
  have b30 : v 30 := u5x2 h.g14.c1644 b26 (neg2 b77) b71 b72
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  exact u5x5 h.g12.c1400 b18 (neg2 b73) b22 b71 b72

theorem d19812 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ ¬ v 69 ∨ v 26 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b75 : ¬ v 75 := u3x1 h.g23.c3245 (neg2 b120) b18
  have b79 : ¬ v 79 := u3x1 h.g23.c3246 (neg2 b120) b26
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b6 : v 6 := u4x2 (d17356 v h) b106 b107 (neg2 b69)
  have b27 : v 27 := u5x2 (d16165 v h) b107 b111 b110 b106
  exact u4x4 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25) (neg2 b27)

theorem d19813 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 43 ∨ v 34 ∨ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 154 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b69 : v 69 := u7x4 (d12372 v h) b72 b18 b71 b26 (neg2 b17) (neg2 b25)
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b156 : ¬ v 156 := u7x0 (d19811 v h) b71 b43 b26 b72 b74 b18
  have b120 : ¬ v 120 := u5x0 (d19812 v h) (neg2 b69) b26 b74 b18
  have b76 : ¬ v 76 := u8x0 (d19805 v h) b120 b156 b118 b4 b154 (neg2 b70) b18
  have b33 : v 33 := u7x2 (d18662 v h) b43 (neg2 b25) b76 b189 (neg2 b3) b18
  have b73 : v 73 := u4x1 (d11400 v h) b76 (neg2 b33) (neg2 b25)
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  have b29 : v 29 := u5x1 h.g14.c1671 b26 b30 b71 b72
  have b37 : v 37 := u5x1 h.g16.c1915 b34 b38 b71 b72
  exact u4x4 h.g6.c508 (neg2 b25) (neg2 b29) (neg2 b33) (neg2 b37)

theorem d19814 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 71 ∨ v 34 ∨ v 4 ∨ v 154 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b118 : v 118 := u8x3 (d19805 v h) (neg2 b76) b120 b156 b4 b154 (neg2 b70) b18
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b81 : v 81 := u2x1 h.g23.c3226 (neg2 b118)
  have b33 : ¬ v 33 := u10x1 (d19755 v h) (neg2 b76) b158 b228 b192 b120 b34 b4 b74 b18
  exact u2x2 (d7928 v h) (neg2 b81) b33

theorem d19815 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 33 ∨ v 76 ∨ v 228 ∨ v 192 ∨ v 120 ∨ v 156 ∨ v 43 ∨ ¬ v 2 ∨ v 34 ∨ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b73 : v 73 := u4x1 (d11400 v h) b76 (neg2 b33) (neg2 b25)
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b79 : v 79 := u6x0 (d15596 v h) b78 (neg2 b17) b80 (neg2 b33) (neg2 b3)
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b77 : v 77 := u7x6 (d12514 v h) b78 (neg2 b3) (neg2 b17) (neg2 b83) b80 (neg2 b33)
  have b27 : v 27 := u5x0 h.g15.c1710 (neg2 b77) b74 (neg2 b79) b76
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b5 : ¬ v 5 := u17x11 (d18641 v h) b122 (neg2 b158) b156 b228 b192 b120 b4 (neg2 b2) b154 b190 b226 b6 b43 (neg2 b70) b118 b18
  exact u13x13 (d18498 v h) b5 b72 (neg2 b157) b266 (neg2 b2) b26 b19 b6 (neg2 b25) b74 b76 (neg2 b3) b18

theorem d19816 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 79 ∨ v 80 ∨ v 158 ∨ v 118 ∨ v 76 ∨ v 43 ∨ ¬ v 2 ∨ v 26 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b77 : ¬ v 77 := u5x1 h.g15.c1710 b27 b74 (neg2 b79) b76
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b6 : ¬ v 6 := u8x2 (d18718 v h) b80 b78 b27 b43 b77 (neg2 b70) b106
  exact u13x13 (d18648 v h) b158 b26 (neg2 b2) (neg2 b5) b6 b43 b27 (neg2 b25) b74 b118 b76 (neg2 b3) b18

theorem d19817 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 34 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : v 2 := u3x0 (d19729 v h) b34 b189
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u7x0 (d19810 v h) b189 b4 b72 b41 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b71 : v 71 := u10x0 (d19813 v h) b43 b34 b26 b189 b4 b72 b154 b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b76 : ¬ v 76 := u7x0 (d19814 v h) (neg2 b71) b34 b4 b154 b74 b18
  have b33 : v 33 := u7x2 (d18662 v h) b43 (neg2 b25) b76 b189 (neg2 b3) b18
  have b73 : v 73 := u4x1 (d11400 v h) b76 (neg2 b33) (neg2 b25)
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b158 : ¬ v 158 := u16x0 (d19815 v h) (neg2 b33) b76 b228 b192 b120 b156 b43 (neg2 b2) b34 b26 b4 b72 b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b80 : ¬ v 80 := u3x1 h.g23.c3254 (neg2 b121) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b79 : v 79 := u6x0 (d15596 v h) b78 (neg2 b17) b80 (neg2 b33) (neg2 b3)
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b27 : v 27 := u11x0 (d19816 v h) (neg2 b79) b80 b158 b118 b76 b43 (neg2 b2) b26 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  exact u10x10 (d17529 v h) (neg2 b25) b158 b230 b4 b192 (neg2 b27) b6 (neg2 b33) b193 (neg2 b70)

theorem d19818 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 69 ∨ v 26 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b6 : v 6 := u4x2 (d17356 v h) b106 b107 (neg2 b69)
  have b27 : v 27 := u5x2 (d16165 v h) b107 b111 b110 b106
  exact u4x4 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25) (neg2 b27)

theorem d19819 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 27 ∨ v 80 ∨ v 76 ∨ ¬ v 69 ∨ v 78 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b73 : v 73 := u7x0 (d18630 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b75 : v 75 := u7x0 (d18643 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b107 : v 107 := u4x1 (d17356 v h) b106 b6 (neg2 b69)
  have b77 : ¬ v 77 := u7x0 (d16846 v h) b6 (neg2 b70) b74 b27 (neg2 b69) b76
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  exact u4x4 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d19820 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 6 ∨ v 27 ∨ v 80 ∨ ¬ v 69 ∨ ¬ v 43 ∨ v 78 ∨ v 106 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b5 : ¬ v 5 := u7x3 (d18202 v h) (neg2 b43) b77 b80 b78 (neg2 b6) (neg2 b69)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  exact u3x3 h.g22.c3146 (neg2 b107) (neg2 b79) b27

theorem d19821 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 83 ∨ v 80 ∨ v 76 ∨ v 10 ∨ ¬ v 69 ∨ ¬ v 43 ∨ v 78 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b6 : v 6 := u11x0 (d19819 v h) b27 b80 b76 (neg2 b69) b78 (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70) b74
  have b77 : v 77 := u8x0 (d19820 v h) (neg2 b6) b27 b80 (neg2 b69) (neg2 b43) b78 b106
  have b79 : ¬ v 79 := u5x3 h.g15.c1710 b27 (neg2 b77) b74 b76
  have b107 : v 107 := u4x1 (d17357 v h) b106 (neg2 b77) b27
  have b8 : v 8 := u5x0 h.g11.c1246 b10 b78 b79 b80
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  exact u7x7 (d18178 v h) (neg2 b43) (neg2 b8) b79 b80 b78 (neg2 b35) (neg2 b6)

theorem d19822 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 118 ∨ v 4 ∨ ¬ v 2 ∨ v 26 ∨ ¬ v 43 ∨ ¬ v 25 ∨ v 74 ∨ v 18 ∨ v 76 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b73 : ¬ v 73 := u12x3 (d18501 v h) b4 (neg2 b43) (neg2 b2) b26 (neg2 b27) (neg2 b25) b74 b118 b76 (neg2 b3) b18
  exact u12x12 (d18457 v h) b4 (neg2 b43) (neg2 b2) b73 b26 (neg2 b27) (neg2 b25) b74 b118 b76 (neg2 b3) b18

theorem d19823 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ v 27 ∨ v 76 ∨ v 10 ∨ ¬ v 69 ∨ ¬ v 43 ∨ v 82 ∨ v 78 ∨ v 26 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b83 : ¬ v 83 := u13x1 (d19821 v h) b27 b80 b76 b10 (neg2 b69) (neg2 b43) b78 (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70) b74
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  exact u2x2 h.g23.c3209 (neg2 b115) b83

theorem d19824 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 34 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b43 : v 43 := u8x0 (d19817 v h) b34 b189 b4 b72 b41 b74 b18
  have b2 : v 2 := u3x0 (d19729 v h) b34 b189
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b26 : ¬ v 26 := u7x0 (d19810 v h) b189 b4 b72 b41 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b69 : v 69 := u7x4 (d12372 v h) b72 b18 b71 b26 (neg2 b17) (neg2 b25)
  have b10 : ¬ v 10 := u8x0 (d15760 v h) b71 b18 b72 b26 (neg2 b3) (neg2 b25) (neg2 b17)
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b120 : ¬ v 120 := u5x0 (d19812 v h) (neg2 b69) b26 b74 b18
  have b156 : ¬ v 156 := u5x0 (d19818 v h) (neg2 b69) b26 b74 b18
  have b76 : ¬ v 76 := u8x0 (d19805 v h) b120 b156 b118 b4 b154 (neg2 b70) b18
  have b27 : ¬ v 27 := u11x0 (d19822 v h) b118 b4 (neg2 b2) b26 (neg2 b43) (neg2 b25) b74 b18 b76 (neg2 b3)
  have b157 : ¬ v 157 := u15x0 (d19823 v h) b27 b76 b10 (neg2 b69) (neg2 b43) b82 b78 b26 b41 (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70) b74
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b80 : ¬ v 80 := u3x1 h.g23.c3254 (neg2 b121) b26
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u11x0 (d19819 v h) b27 b80 b76 (neg2 b69) b78 (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70) b74
  have b77 : v 77 := u8x0 (d19820 v h) (neg2 b6) b27 b80 (neg2 b69) (neg2 b43) b78 b106
  have b79 : ¬ v 79 := u5x3 h.g15.c1710 b27 (neg2 b77) b74 b76
  have b75 : v 75 := u5x3 h.g15.c1707 b27 (neg2 b77) b74 b76
  have b8 : v 8 := u5x0 h.g11.c1246 b10 b78 b79 b80
  have b5 : ¬ v 5 := u14x3 (d18599 v h) b158 (neg2 b75) b4 b34 b26 (neg2 b6) b27 (neg2 b25) b74 b118 b76 (neg2 b3) b18
  have b35 : ¬ v 35 := u7x5 (d18178 v h) (neg2 b43) (neg2 b8) b79 b80 b78 (neg2 b6)
  exact u4x4 (d19527 v h) b5 b35 b189 (neg2 b163)

theorem d19825 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 80 ∨ v 27 ∨ v 76 ∨ ¬ v 71 ∨ v 78 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b73 : v 73 := u7x0 (d18630 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b75 : v 75 := u7x0 (d18643 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b77 : ¬ v 77 := u4x2 (d17357 v h) b106 b107 b27
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  exact u5x5 h.g11.c1204 b8 b77 (neg2 b70) (neg2 b71) b80

theorem d19826 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 6 ∨ v 80 ∨ v 27 ∨ v 76 ∨ ¬ v 71 ∨ ¬ v 43 ∨ v 78 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b77 : ¬ v 77 := u5x1 h.g15.c1707 b27 b74 b75 b76
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  exact u7x7 (d18201 v h) (neg2 b8) (neg2 b43) b77 b80 (neg2 b5) b78 (neg2 b6)

theorem d19827 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 75 ∨ ¬ v 83 ∨ v 80 ∨ v 27 ∨ v 76 ∨ ¬ v 71 ∨ ¬ v 2 ∨ v 78 ∨ v 72 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b6 : v 6 := u11x0 (d19825 v h) b80 b27 b76 (neg2 b71) b78 (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70) b74
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b10 : v 10 := u5x1 h.g12.c1258 b8 (neg2 b70) (neg2 b71) b80
  have b111 : ¬ v 111 := u3x0 h.g22.c3178 (neg2 b71) b8
  have b77 : v 77 := u5x1 h.g11.c1204 b8 (neg2 b70) (neg2 b71) b80
  have b69 : ¬ v 69 := u5x1 h.g11.c1231 b8 (neg2 b70) (neg2 b71) b80
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b107 : v 107 := u5x0 (d16165 v h) b111 b27 b110 b106
  have b79 : ¬ v 79 := u5x3 h.g15.c1710 b27 (neg2 b77) b74 b76
  have b35 : ¬ v 35 := u14x0 (d12246 v h) (neg2 b10) b80 (neg2 b22) (neg2 b2) b72 b79 b69 (neg2 b7) (neg2 b20) b76 b74 b78 (neg2 b6)
  exact u3x3 h.g22.c3147 (neg2 b107) (neg2 b83) b35

theorem d19828 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ v 27 ∨ v 76 ∨ ¬ v 71 ∨ ¬ v 43 ∨ ¬ v 2 ∨ v 82 ∨ v 26 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b6 : v 6 := u11x0 (d19825 v h) b80 b27 b76 (neg2 b71) b78 (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70) b74
  have b75 : v 75 := u10x0 (d19826 v h) (neg2 b6) b80 b27 b76 (neg2 b71) (neg2 b43) b78 (neg2 b70) b74
  have b73 : ¬ v 73 := u12x0 (d19827 v h) (neg2 b75) (neg2 b83) b80 b27 b76 (neg2 b71) (neg2 b2) b78 b72 b74 b18
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b79 : ¬ v 79 := u5x3 h.g14.c1683 b27 b73 b74 b76
  have b35 : v 35 := u5x0 h.g16.c1927 b73 b74 (neg2 b83) b76
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b8 : ¬ v 8 := u7x1 (d18178 v h) (neg2 b43) b79 b80 b78 (neg2 b35) (neg2 b6)
  have b10 : v 10 := u5x1 h.g12.c1261 b8 (neg2 b70) b14 b80
  have b69 : ¬ v 69 := u5x1 h.g11.c1225 b8 b78 b14 b80
  have b22 : v 22 := u5x2 h.g12.c1379 b18 b69 b23 b72
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b20 : v 20 := u8x4 (d15247 v h) b80 b8 b78 (neg2 b70) b79 (neg2 b3) (neg2 b17)
  exact u14x14 (d12246 v h) (neg2 b35) (neg2 b10) b80 (neg2 b22) (neg2 b2) b72 b79 b69 (neg2 b7) (neg2 b20) b76 b74 b78 (neg2 b6)

theorem d19829 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 122 ∨ v 27 ∨ v 76 ∨ v 26 ∨ v 4 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b73 : v 73 := u7x0 (d18630 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b75 : v 75 := u7x0 (d18643 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  exact u13x13 (d18644 v h) b4 (neg2 b122) b26 (neg2 b75) (neg2 b73) b6 b27 (neg2 b25) b74 b118 b76 (neg2 b17) b18

theorem d19830 (v : Nat → Prop) (h : Inputs v) : v 118 ∨ v 158 ∨ v 27 ∨ v 76 ∨ ¬ v 71 ∨ ¬ v 43 ∨ v 34 ∨ v 26 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b118 : ¬ v 118 := fun z => rejected (Or.inl z)
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b6 : v 6 := u8x0 (d19829 v h) (neg2 b122) b27 b76 b26 b4 b74 b18
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b2 : v 2 := u3x0 (d19729 v h) b34 b189
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b80 : ¬ v 80 := u3x1 h.g23.c3254 (neg2 b121) b26
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b75 : v 75 := u10x0 (d19826 v h) (neg2 b6) b80 b27 b76 (neg2 b71) (neg2 b43) b78 (neg2 b70) b74
  have b5 : ¬ v 5 := u14x3 (d18599 v h) b158 (neg2 b75) b4 b34 b26 (neg2 b6) b27 (neg2 b25) b74 b118 b76 (neg2 b3) b18
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b35 : v 35 := u4x1 (d19527 v h) b5 b189 (neg2 b163)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b8 : ¬ v 8 := u7x1 (d18178 v h) (neg2 b43) b79 b80 b78 (neg2 b35) (neg2 b6)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b20 : v 20 := u8x4 (d15247 v h) b80 b8 b78 (neg2 b70) b79 (neg2 b3) (neg2 b17)
  have b10 : v 10 := u5x1 h.g12.c1258 b8 (neg2 b70) (neg2 b71) b80
  have b69 : ¬ v 69 := u5x1 h.g11.c1231 b8 (neg2 b70) (neg2 b71) b80
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  exact u14x14 (d12246 v h) (neg2 b35) (neg2 b10) b80 (neg2 b22) (neg2 b2) b72 b79 b69 (neg2 b7) (neg2 b20) b76 b74 b78 (neg2 b6)

theorem d19831 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ v 76 ∨ ¬ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b118 : v 118 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b81 : v 81 := u2x1 h.g23.c3226 (neg2 b118)
  have b73 : ¬ v 73 := u3x1 h.g23.c3229 (neg2 b118) b18
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  exact u4x4 (d11400 v h) b76 b73 (neg2 b33) (neg2 b25)

theorem d19832 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b26 : ¬ v 26 := u7x0 (d19810 v h) b189 b4 b72 b41 b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b2 : v 2 := u3x0 (d19729 v h) b34 b189
  have b43 : v 43 := u8x0 (d19817 v h) b34 b189 b4 b72 b41 b74 b18
  have b71 : v 71 := u8x0 (d19824 v h) b34 b189 b4 b72 b41 b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b76 : ¬ v 76 := u7x0 (d19814 v h) (neg2 b71) b34 b4 b154 b74 b18
  have b118 : ¬ v 118 := u4x0 (d19831 v h) b76 (neg2 b25) b18
  have b27 : ¬ v 27 := u11x0 (d19822 v h) b118 b4 (neg2 b2) b26 (neg2 b43) (neg2 b25) b74 b18 b76 (neg2 b3)
  have b158 : v 158 := u13x1 (d19830 v h) b118 b27 b76 (neg2 b71) (neg2 b43) b34 b26 b189 b4 b72 b74 b18
  have b157 : ¬ v 157 := u12x0 (d19828 v h) b27 b76 (neg2 b71) (neg2 b43) (neg2 b2) b82 b26 b72 b41 b74 b18
  exact u6x6 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158) b154

theorem d19833 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 6 ∨ v 80 ∨ v 27 ∨ v 76 ∨ v 78 ∨ v 189 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b33 : v 33 := u7x2 (d18662 v h) b43 (neg2 b25) b76 b189 (neg2 b3) b18
  have b77 : v 77 := u8x5 (d18718 v h) b80 b78 (neg2 b6) b27 b43 (neg2 b70) b106
  have b79 : v 79 := u6x0 (d15596 v h) b78 (neg2 b17) b80 (neg2 b33) (neg2 b3)
  exact u5x5 h.g15.c1710 b27 (neg2 b77) b74 (neg2 b79) b76

theorem d19834 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ v 27 ∨ v 76 ∨ v 71 ∨ ¬ v 34 ∨ v 26 ∨ v 189 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b10 : ¬ v 10 := u8x0 (d15760 v h) b71 b18 b72 b26 (neg2 b3) (neg2 b25) (neg2 b17)
  have b69 : v 69 := u7x4 (d12372 v h) b72 b18 b71 b26 (neg2 b17) (neg2 b25)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b6 : v 6 := u11x0 (d19819 v h) b27 b80 b76 (neg2 b69) b78 (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70) b74
  have b43 : v 43 := u9x0 (d19833 v h) (neg2 b6) b80 b27 b76 b78 b189 b74 b18
  have b82 : v 82 := u15x6 (d19823 v h) (neg2 b157) b27 b76 b10 (neg2 b69) (neg2 b43) b78 b26 b41 (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70) b74
  have b83 : ¬ v 83 := u13x1 (d19821 v h) b27 b80 b76 b10 (neg2 b69) (neg2 b43) b78 (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70) b74
  have b77 : v 77 := u8x0 (d19820 v h) (neg2 b6) b27 b80 (neg2 b69) (neg2 b43) b78 b106
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b30 : v 30 := u5x2 h.g14.c1644 b26 (neg2 b77) b71 b72
  have b79 : ¬ v 79 := u5x3 h.g15.c1710 b27 (neg2 b77) b74 b76
  have b31 : v 31 := u5x3 h.g15.c1713 b27 (neg2 b77) b74 b76
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b33 : ¬ v 33 := u6x4 (d15596 v h) b79 b78 (neg2 b17) b80 (neg2 b3)
  have b8 : v 8 := u5x0 h.g11.c1228 (neg2 b69) (neg2 b70) b79 b80
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b21 : v 21 := u5x1 h.g12.c1427 b18 b22 b71 b72
  have b73 : ¬ v 73 := u5x1 h.g12.c1400 b18 b22 b71 b72
  have b35 : ¬ v 35 := u7x5 (d18178 v h) (neg2 b43) (neg2 b8) b79 b80 b78 (neg2 b6)
  have b49 : ¬ v 49 := u8x0 (d18175 v h) (neg2 b21) (neg2 b8) b79 b80 b78 (neg2 b17) (neg2 b3)
  have b5 : ¬ v 5 := u8x1 (d12194 v h) b80 b10 b14 b79 b78 (neg2 b70) (neg2 b6)
  have b39 : v 39 := u5x3 h.g16.c1939 b35 b73 (neg2 b82) b76
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b68 : v 68 := u11x3 (d18443 v h) b67 (neg2 b39) b66 b41 (neg2 b43) b49 b73 b74 b33 b76
  have b2 : ¬ v 2 := u4x0 h.g1.c96 (neg2 b13) (neg2 b34) (neg2 b39)
  exact u3x3 h.g25.c3483 (neg2 b157) (neg2 b68) b2

theorem d19835 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 71 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b26 : ¬ v 26 := u7x0 (d19810 v h) b189 b4 b72 b41 b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b69 : v 69 := u7x4 (d12372 v h) b72 b18 b71 b26 (neg2 b17) (neg2 b25)
  have b120 : ¬ v 120 := u5x0 (d19812 v h) (neg2 b69) b26 b74 b18
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b156 : ¬ v 156 := u5x0 (d19818 v h) (neg2 b69) b26 b74 b18
  have b76 : ¬ v 76 := u8x0 (d19805 v h) b120 b156 b118 b4 b154 (neg2 b70) b18
  have b34 : v 34 := u7x0 (d19832 v h) b189 b4 b72 b41 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b157 : ¬ v 157 := u11x0 (d19834 v h) b27 b76 b71 (neg2 b34) b26 b189 b72 b41 b74 b18
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b6 : v 6 := u8x0 (d19829 v h) (neg2 b122) b27 b76 b26 b4 b74 b18
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b80 : ¬ v 80 := u3x1 h.g23.c3254 (neg2 b121) b26
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b43 : v 43 := u9x0 (d19833 v h) (neg2 b6) b80 b27 b76 b78 b189 b74 b18
  have b42 : ¬ v 42 := u6x0 (d19802 v h) (neg2 b43) (neg2 b163) (neg2 b2) (neg2 b34) b189
  have b77 : v 77 := u8x0 (d19820 v h) (neg2 b6) b27 b80 (neg2 b69) (neg2 b43) b78 b106
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b75 : v 75 := u5x3 h.g15.c1707 b27 (neg2 b77) b74 b76
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  exact u10x10 (d18441 v h) (neg2 b261) b85 b42 b161 b120 b4 b160 (neg2 b70) b118 b18

theorem d19836 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b26 : ¬ v 26 := u7x0 (d19810 v h) b189 b4 b72 b41 b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b69 : v 69 := u7x4 (d12372 v h) b72 b18 b71 b26 (neg2 b17) (neg2 b25)
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b120 : ¬ v 120 := u5x0 (d19812 v h) (neg2 b69) b26 b74 b18
  have b156 : ¬ v 156 := u5x0 (d19818 v h) (neg2 b69) b26 b74 b18
  have b76 : ¬ v 76 := u8x0 (d19805 v h) b120 b156 b118 b4 b154 (neg2 b70) b18
  have b27 : v 27 := u8x0 (d19835 v h) b71 b189 b4 b72 b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b33 : v 33 := u7x2 (d18526 v h) (neg2 b27) (neg2 b25) b76 b189 (neg2 b3) b18
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b73 : v 73 := u7x6 (d14814 v h) b76 b6 b35 (neg2 b3) b74 (neg2 b33)
  have b14 : v 14 := u5x3 h.g11.c1144 b6 (neg2 b69) b74 b76
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b29 : v 29 := u5x1 h.g14.c1677 b26 b30 b31 b72
  have b37 : v 37 := u5x1 h.g16.c1984 b35 b74 b39 b76
  exact u4x4 h.g6.c508 (neg2 b25) (neg2 b29) (neg2 b33) (neg2 b37)

theorem d19837 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ ¬ v 71 ∨ v 26 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b118 : v 118 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b81 : v 81 := u2x1 h.g23.c3226 (neg2 b118)
  have b73 : ¬ v 73 := u3x1 h.g23.c3229 (neg2 b118) b18
  have b77 : ¬ v 77 := u3x1 h.g23.c3230 (neg2 b118) b26
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b6 : v 6 := u4x0 (d17564 v h) (neg2 b71) (neg2 b70) b73
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b79 : v 79 := u8x5 (d15611 v h) b77 (neg2 b70) (neg2 b17) (neg2 b75) b78 (neg2 b33) (neg2 b3)
  exact u3x3 h.g22.c3146 (neg2 b107) (neg2 b79) b27

theorem d19838 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 2 ∨ ¬ v 43 ∨ v 80 ∨ ¬ v 88 ∨ v 27 ∨ v 76 ∨ ¬ v 71 ∨ v 78 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b6 : v 6 := u11x0 (d19825 v h) b80 b27 b76 (neg2 b71) b78 (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70) b74
  have b75 : v 75 := u10x0 (d19826 v h) (neg2 b6) b80 b27 b76 (neg2 b71) (neg2 b43) b78 (neg2 b70) b74
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b83 : ¬ v 83 := u12x2 (d19827 v h) (neg2 b73) (neg2 b75) b80 b27 b76 (neg2 b71) (neg2 b2) b78 b72 b74 b18
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b10 : v 10 := u5x1 h.g12.c1258 b8 (neg2 b70) (neg2 b71) b80
  have b111 : ¬ v 111 := u3x0 h.g22.c3178 (neg2 b71) b8
  have b77 : v 77 := u5x1 h.g11.c1204 b8 (neg2 b70) (neg2 b71) b80
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b45 : ¬ v 45 := u4x3 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b43)
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b79 : ¬ v 79 := u5x3 h.g15.c1710 b27 (neg2 b77) b74 b76
  have b67 : v 67 := u5x3 h.g17.c2142 b41 b45 b66 (neg2 b88)
  have b44 : v 44 := u5x0 h.g18.c2384 b45 b78 b79 b80
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  exact u4x4 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43) (neg2 b44)

theorem d19839 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 14 ∨ v 79 ∨ ¬ v 43 ∨ ¬ v 6 ∨ v 80 ∨ ¬ v 88 ∨ v 78 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b10 : v 10 := u8x2 (d12194 v h) b80 (neg2 b5) b14 b79 b78 (neg2 b70) (neg2 b6)
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b45 : ¬ v 45 := u4x3 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b43)
  exact u5x5 h.g18.c2385 b44 b45 b78 b79 (neg2 b88)

theorem d19840 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 43 ∨ v 80 ∨ ¬ v 88 ∨ v 27 ∨ v 76 ∨ ¬ v 71 ∨ ¬ v 34 ∨ v 78 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b6 : v 6 := u11x0 (d19825 v h) b80 b27 b76 (neg2 b71) b78 (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70) b74
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b73 : ¬ v 73 := u13x0 (d19838 v h) (neg2 b2) (neg2 b43) b80 (neg2 b88) b27 b76 (neg2 b71) b78 b72 b41 b74 b18
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b79 : ¬ v 79 := u5x3 h.g14.c1683 b27 b73 b74 b76
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b37 : v 37 := u5x1 h.g17.c2059 b36 b78 b79 b80
  have b5 : ¬ v 5 := u9x0 (d19839 v h) b14 b79 (neg2 b43) (neg2 b6) b80 (neg2 b88) b78 (neg2 b70)
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b35 : v 35 := u5x0 h.g16.c1930 b73 b74 b39 b76
  have b8 : ¬ v 8 := u7x1 (d18178 v h) (neg2 b43) b79 b80 b78 (neg2 b35) (neg2 b6)
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  exact u5x5 h.g12.c1258 b8 b10 (neg2 b70) (neg2 b71) b80

theorem d19841 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 2 ∨ ¬ v 75 ∨ ¬ v 43 ∨ ¬ v 6 ∨ v 80 ∨ ¬ v 88 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b71 : v 71 := u7x0 (d19836 v h) b189 b4 b72 b41 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u7x0 (d19810 v h) b189 b4 b72 b41 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b10 : v 10 := u5x1 h.g12.c1258 b8 (neg2 b70) (neg2 b71) b80
  have b111 : ¬ v 111 := u3x0 h.g22.c3178 (neg2 b71) b8
  have b45 : ¬ v 45 := u4x3 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b43)
  have b11 : ¬ v 11 := u6x2 (d18416 v h) b111 b110 (neg2 b22) b112 (neg2 b73)
  have b67 : v 67 := u5x3 h.g17.c2142 b41 b45 b66 (neg2 b88)
  exact u4x4 (d13487 v h) (neg2 b67) b4 b11 b2

theorem d19842 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ v 27 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b71 : v 71 := u7x0 (d19836 v h) b189 b4 b72 b41 b74 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b26 : ¬ v 26 := u7x0 (d19810 v h) b189 b4 b72 b41 b74 b18
  have b118 : ¬ v 118 := u5x0 (d19837 v h) (neg2 b71) b26 b74 b18
  have b76 : ¬ v 76 := u8x0 (d19805 v h) b120 b156 b118 b4 b154 (neg2 b70) b18
  have b34 : v 34 := u7x0 (d19832 v h) b189 b4 b72 b41 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b6 : v 6 := u11x0 (d19825 v h) b80 b27 b76 (neg2 b71) b78 (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70) b74
  have b43 : v 43 := u9x0 (d19833 v h) (neg2 b6) b80 b27 b76 b78 b189 b74 b18
  have b75 : v 75 := u10x0 (d19826 v h) (neg2 b6) b80 b27 b76 (neg2 b71) (neg2 b43) b78 (neg2 b70) b74
  have b2 : ¬ v 2 := u13x0 (d19840 v h) (neg2 b43) b80 (neg2 b88) b27 b76 (neg2 b71) (neg2 b34) b78 b72 b41 b74 b18
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b73 : ¬ v 73 := u13x0 (d19841 v h) b2 (neg2 b75) (neg2 b43) (neg2 b6) b80 (neg2 b88) b189 b4 b72 b41 b74 b18
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b49 : ¬ v 49 := u7x0 (d11908 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b79 : ¬ v 79 := u5x3 h.g14.c1683 b27 b73 b74 b76
  have b67 : v 67 := u11x0 (d18463 v h) b68 (neg2 b88) b41 (neg2 b43) b66 b49 b73 b74 b33 b76
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  exact u9x9 (d19839 v h) (neg2 b5) b14 b79 (neg2 b43) (neg2 b6) b80 (neg2 b88) b78 (neg2 b70)

theorem d19843 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b71 : v 71 := u7x0 (d19836 v h) b189 b4 b72 b41 b74 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b26 : ¬ v 26 := u7x0 (d19810 v h) b189 b4 b72 b41 b74 b18
  have b118 : ¬ v 118 := u5x0 (d19837 v h) (neg2 b71) b26 b74 b18
  have b76 : ¬ v 76 := u8x0 (d19805 v h) b120 b156 b118 b4 b154 (neg2 b70) b18
  have b34 : v 34 := u7x0 (d19832 v h) b189 b4 b72 b41 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b157 : ¬ v 157 := u8x0 (d19842 v h) b27 b189 b4 b72 b41 b74 b18
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b6 : v 6 := u8x0 (d19829 v h) (neg2 b122) b27 b76 b26 b4 b74 b18
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b80 : ¬ v 80 := u3x1 h.g23.c3254 (neg2 b121) b26
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b43 : v 43 := u9x0 (d19833 v h) (neg2 b6) b80 b27 b76 b78 b189 b74 b18
  have b42 : ¬ v 42 := u6x0 (d19802 v h) (neg2 b43) (neg2 b163) (neg2 b2) (neg2 b34) b189
  have b88 : ¬ v 88 := u13x3 (d19840 v h) (neg2 b2) (neg2 b43) b80 b27 b76 (neg2 b71) (neg2 b34) b78 b72 b41 b74 b18
  have b75 : v 75 := u10x0 (d19826 v h) (neg2 b6) b80 b27 b76 (neg2 b71) (neg2 b43) b78 (neg2 b70) b74
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  exact u5x5 (d17169 v h) b85 (neg2 b163) b161 b162 b160

theorem d19844 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : ¬ v 26 := u7x0 (d19810 v h) b189 b4 b72 b41 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b71 : v 71 := u7x0 (d19836 v h) b189 b4 b72 b41 b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b118 : ¬ v 118 := u5x0 (d19837 v h) (neg2 b71) b26 b74 b18
  have b76 : ¬ v 76 := u8x0 (d19805 v h) b120 b156 b118 b4 b154 (neg2 b70) b18
  have b27 : v 27 := u7x0 (d19843 v h) b189 b4 b72 b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b33 : v 33 := u7x2 (d18526 v h) (neg2 b27) (neg2 b25) b76 b189 (neg2 b3) b18
  have b80 : ¬ v 80 := u9x5 (d16161 v h) (neg2 b71) (neg2 b27) (neg2 b70) b4 b26 (neg2 b25) b118 b6
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b69 : ¬ v 69 := u5x1 h.g11.c1150 b6 (neg2 b70) (neg2 b71) b76
  have b10 : v 10 := u5x1 h.g11.c1168 b6 b74 (neg2 b71) b76
  have b79 : v 79 := u6x0 (d15596 v h) b78 (neg2 b17) b80 (neg2 b33) (neg2 b3)
  have b37 : ¬ v 37 := u4x3 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b33)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b75 : v 75 := u5x3 h.g16.c1978 b35 b37 b74 b76
  have b22 : v 22 := u5x2 h.g13.c1430 b18 b21 (neg2 b75) b72
  exact u4x4 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25) (neg2 b30)

theorem d19845 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 197 ∨ v 233 ∨ v 235 ∨ v 43 ∨ ¬ v 158 ∨ v 290 ∨ v 346 ∨ v 374 ∨ v 69 ∨ v 6 ∨ ¬ v 73 ∨ ¬ v 76 ∨ v 71 ∨ v 72 ∨ v 101 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inl z))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b290 : ¬ v 290 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b199 : v 199 := u5x3 h.g35.c4510 b18 b34 (neg2 b158) b235
  have b19 : v 19 := u9x1 (d19639 v h) (neg2 b76) b233 b197 (neg2 b73) b196 b34 (neg2 b158) b18
  have b35 : ¬ v 35 := u4x2 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b38)
  have b230 : ¬ v 230 := u9x0 (d10509 v h) b346 b374 b290 b82 b345 b373 b289 b34
  exact u5x5 h.g37.c4766 b6 b35 b43 (neg2 b199) b230

theorem d19846 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 122 ∨ ¬ v 34 ∨ v 43 ∨ v 6 ∨ v 30 ∨ ¬ v 156 ∨ v 193 ∨ ¬ v 26 ∨ v 4 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b42 : ¬ v 42 := u7x0 (d19800 v h) b75 b30 (neg2 b2) (neg2 b34) (neg2 b26) b74
  have b194 : v 194 := u9x1 (d19765 v h) b6 b122 b43 (neg2 b2) (neg2 b156) (neg2 b26) b74 b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  exact u6x6 (d16896 v h) b4 (neg2 b70) (neg2 b194) b190 b192 b193

theorem d19847 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 197 ∨ v 125 ∨ v 235 ∨ ¬ v 158 ∨ v 81 ∨ v 6 ∨ ¬ v 73 ∨ ¬ v 76 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inl z))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  exact u12x12 (d18856 v h) b6 b126 b235 b81 b198 b19 (neg2 b73) b125 b197 (neg2 b158) (neg2 b70) b18

theorem d19848 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 158 ∨ v 290 ∨ v 346 ∨ v 374 ∨ v 6 ∨ ¬ v 156 ∨ ¬ v 76 ∨ v 71 ∨ ¬ v 26 ∨ v 349 ∨ v 4 ∨ v 72 ∨ v 348 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b290 : ¬ v 290 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b69 : ¬ v 69 := u4x3 (d17356 v h) b106 b107 b6
  have b33 : ¬ v 33 := u7x0 (d15246 v h) b71 b72 b69 (neg2 b26) (neg2 b25) (neg2 b17)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b235 : ¬ v 235 := u5x1 (d17044 v h) b43 (neg2 b87) b348 b349
  have b125 : ¬ v 125 := u3x0 h.g24.c3280 (neg2 b87) b43
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b34 : v 34 := u17x0 (d19845 v h) b197 b233 b235 b43 (neg2 b158) b290 b346 b374 b69 b6 (neg2 b73) (neg2 b76) b71 b72 b101 b18
  have b19 : v 19 := u11x0 (d19847 v h) b197 b125 b235 (neg2 b158) b81 b6 (neg2 b73) (neg2 b76) (neg2 b70) b18
  have b11 : ¬ v 11 := u4x1 h.g0.c44 (neg2 b5) (neg2 b19) (neg2 b22)
  have b2 : v 2 := u4x2 (d7862 v h) b72 b71 b11
  have b42 : ¬ v 42 := u7x0 (d19800 v h) b75 b30 (neg2 b2) (neg2 b34) (neg2 b26) b74
  have b122 : v 122 := u12x1 (d19846 v h) (neg2 b2) (neg2 b34) b43 b6 b30 (neg2 b156) b193 (neg2 b26) b4 b74 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  exact u6x6 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b120 b118

theorem d19849 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 43 ∨ ¬ v 158 ∨ v 290 ∨ v 346 ∨ v 374 ∨ v 81 ∨ v 69 ∨ v 12 ∨ ¬ v 22 ∨ v 118 ∨ ¬ v 5 ∨ ¬ v 156 ∨ ¬ v 76 ∨ v 71 ∨ v 349 ∨ v 275 ∨ v 4 ∨ v 72 ∨ v 348 ∨ v 101 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b290 : ¬ v 290 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b252 : v 252 := u4x0 (d17041 v h) (neg2 b87) b348 b349
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b147 : ¬ v 147 := u2x0 h.g25.c3416 b83
  have b230 : ¬ v 230 := u9x0 (d10509 v h) b346 b374 b290 b82 b345 b373 b289 b34
  have b256 : v 256 := u4x0 (d17083 v h) (neg2 b84) b374 b373
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b39 : v 39 := u5x1 (d17088 v h) (neg2 b252) (neg2 b84) b374 b373
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b48 : v 48 := u5x1 (d17042 v h) (neg2 b256) (neg2 b87) b348 b349
  have b365 : ¬ v 365 := u2x0 h.g54.c7291 b148
  have b23 : ¬ v 23 := u4x1 h.g5.c418 (neg2 b22) (neg2 b38) (neg2 b39)
  have b15 : ¬ v 15 := u4x1 h.g1.c130 (neg2 b5) (neg2 b43) (neg2 b48)
  have b367 : v 367 := u6x2 (d17070 v h) (neg2 b252) b23 b365 (neg2 b76) b366
  have b274 : v 274 := u4x0 (d16909 v h) b275 (neg2 b256) b15
  have b220 : v 220 := u2x1 h.g54.c7307 (neg2 b367)
  have b194 : ¬ v 194 := u3x1 h.g54.c7309 (neg2 b367) b18
  have b153 : ¬ v 153 := u2x1 (d12943 v h) (neg2 b274)
  have b40 : v 40 := u5x1 h.g44.c6131 b15 b153 (neg2 b220) (neg2 b256)
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  exact u4x4 h.g7.c643 (neg2 b38) (neg2 b40) (neg2 b46) (neg2 b48)

theorem d19850 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 122 ∨ ¬ v 43 ∨ ¬ v 252 ∨ ¬ v 156 ∨ ¬ v 76 ∨ ¬ v 26 ∨ v 4 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b23 : ¬ v 23 := u11x5 (d19065 v h) b4 b122 b192 b228 (neg2 b156) (neg2 b73) (neg2 b76) (neg2 b3) (neg2 b70) b18
  have b78 : v 78 := u11x0 (d19767 v h) b228 b192 b122 (neg2 b2) (neg2 b156) (neg2 b76) (neg2 b26) b4 b74 b18
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b250 : v 250 := u5x4 (d17308 v h) b23 (neg2 b73) (neg2 b252) b251
  have b14 : v 14 := u3x2 h.g32.c4081 (neg2 b250) (neg2 b70)
  have b31 : v 31 := u3x2 h.g32.c4083 (neg2 b250) (neg2 b78)
  exact u4x4 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25) (neg2 b31)

theorem d19851 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 34 ∨ ¬ v 43 ∨ v 69 ∨ v 30 ∨ v 75 ∨ ¬ v 87 ∨ v 27 ∨ v 71 ∨ ¬ v 26 ∨ v 349 ∨ v 275 ∨ v 72 ∨ v 348 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b35 : ¬ v 35 := u7x4 (d16532 v h) (neg2 b43) (neg2 b5) b72 (neg2 b34) b69 b71
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b42 : v 42 := u7x3 (d15736 v h) b71 b2 (neg2 b5) (neg2 b43) b72 b69
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b45 : ¬ v 45 := u9x0 (d19799 v h) (neg2 b42) b27 b35 b75 b30 (neg2 b34) (neg2 b26) b74
  exact u5x5 (d17045 v h) (neg2 b244) b45 (neg2 b87) b348 b349

theorem d19852 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 290 ∨ v 346 ∨ v 374 ∨ v 6 ∨ ¬ v 156 ∨ v 27 ∨ ¬ v 76 ∨ v 71 ∨ ¬ v 26 ∨ v 349 ∨ v 275 ∨ v 4 ∨ v 72 ∨ v 348 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b290 : ¬ v 290 := fun z => rejected (Or.inr (Or.inl z))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b69 : ¬ v 69 := u4x3 (d17356 v h) b106 b107 b6
  have b33 : ¬ v 33 := u7x0 (d15246 v h) b71 b72 b69 (neg2 b26) (neg2 b25) (neg2 b17)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b252 : v 252 := u4x0 (d17041 v h) (neg2 b87) b348 b349
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b43 : v 43 := u16x0 (d19848 v h) (neg2 b158) b290 b346 b374 b6 (neg2 b156) (neg2 b76) b71 (neg2 b26) b349 b4 b72 b348 b74 b18
  have b34 : v 34 := u22x0 (d19849 v h) (neg2 b43) (neg2 b158) b290 b346 b374 b81 b69 b12 (neg2 b22) b118 (neg2 b5) (neg2 b156) (neg2 b76) b71 b349 b275 b4 b72 b348 b101 b18
  have b2 : v 2 := u15x0 (d19851 v h) (neg2 b34) (neg2 b43) b69 b30 b75 (neg2 b87) b27 b71 (neg2 b26) b349 b275 b72 b348 b74
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b122 : v 122 := u10x1 (d19850 v h) (neg2 b2) (neg2 b43) (neg2 b252) (neg2 b156) (neg2 b76) (neg2 b26) b4 b74 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  exact u6x6 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b120 b118

theorem d19853 (v : Nat → Prop) (h : Inputs v) : v 158 ∨ ¬ v 156 ∨ ¬ v 76 ∨ v 71 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : ¬ v 158 := fun z => rejected (Or.inl z)
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b34 : ¬ v 34 := u11x4 (d19801 v h) (neg2 b76) (neg2 b22) b158 b71 (neg2 b26) b4 b72 b41 b74 b18
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  exact u2x2 h.g23.c3242 (neg2 b120) b83

theorem d19854 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 158 ∨ ¬ v 156 ∨ v 27 ∨ ¬ v 76 ∨ v 71 ∨ ¬ v 26 ∨ v 349 ∨ ¬ v 189 ∨ v 4 ∨ v 72 ∨ v 348 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b69 : ¬ v 69 := u4x3 (d17356 v h) b106 b107 b6
  have b33 : ¬ v 33 := u7x0 (d15246 v h) b71 b72 b69 (neg2 b26) (neg2 b25) (neg2 b17)
  have b374 : ¬ v 374 := u3x0 h.g55.c7366 (neg2 b189) b33
  have b346 : ¬ v 346 := u3x0 h.g52.c7134 (neg2 b189) b33
  have b290 : ¬ v 290 := u3x0 h.g47.c6670 (neg2 b189) b33
  exact u17x17 (d19852 v h) (neg2 b158) b290 b346 b374 b6 (neg2 b156) b27 (neg2 b76) b71 (neg2 b26) b349 b275 b4 b72 b348 b74 b18

theorem d19855 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 197 ∨ v 233 ∨ v 125 ∨ v 235 ∨ v 43 ∨ ¬ v 6 ∨ ¬ v 158 ∨ v 75 ∨ v 27 ∨ ¬ v 76 ∨ ¬ v 26 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inl z))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b77 : ¬ v 77 := u4x2 (d17357 v h) b106 b107 b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b196 : v 196 := u9x5 (d19639 v h) (neg2 b76) b19 b233 b197 (neg2 b73) b34 (neg2 b158) b18
  have b50 : v 50 := u5x3 h.g35.c4516 b18 b34 (neg2 b158) b235
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b78 : ¬ v 78 := u3x1 h.g28.c3735 (neg2 b196) b27
  have b86 : ¬ v 86 := u3x1 h.g28.c3737 (neg2 b196) b43
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u8x0 (d18718 v h) b78 (neg2 b6) b27 b43 b77 (neg2 b70) b106
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b111 : v 111 := u5x1 (d16165 v h) b107 b27 b110 b106
  have b29 : v 29 := u5x1 h.g15.c1735 b27 b74 b75 (neg2 b80)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b53 : ¬ v 53 := u4x3 h.g6.c570 (neg2 b26) (neg2 b29) (neg2 b50)
  have b163 : ¬ v 163 := u7x2 (d18632 v h) (neg2 b79) b162 b160 b43 b27 b106
  exact u5x5 h.g40.c5266 b21 b127 b163 b53 b235

theorem d19856 (v : Nat → Prop) (h : Inputs v) : v 261 ∨ v 317 ∨ ¬ v 11 ∨ v 37 ∨ v 10 ∨ v 318 ∨ ¬ v 6 ∨ ¬ v 22 ∨ ¬ v 5 ∨ ¬ v 73 ∨ ¬ v 252 ∨ ¬ v 76 ∨ v 275 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : ¬ v 261 := fun z => rejected (Or.inl z)
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b13 : v 13 := u4x3 (d16912 v h) b274 b275 (neg2 b252)
  have b82 : ¬ v 82 := u5x4 (d16987 v h) (neg2 b244) b37 b317 b318
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b23 : ¬ v 23 := u4x3 h.g0.c54 (neg2 b11) (neg2 b13) (neg2 b22)
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  exact u7x7 (d19036 v h) b23 b180 (neg2 b73) b214 b250 b142 (neg2 b76)

theorem d19857 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 266 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr z))
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  exact u4x4 (d17366 v h) b266 b267 (neg2 b122) b18

theorem d19858 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 6 ∨ ¬ v 158 ∨ ¬ v 22 ∨ v 75 ∨ ¬ v 87 ∨ v 27 ∨ ¬ v 76 ∨ ¬ v 26 ∨ v 349 ∨ ¬ v 189 ∨ v 348 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b317 : ¬ v 317 := u2x0 h.g49.c6893 b176
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b77 : ¬ v 77 := u4x2 (d17357 v h) b106 b107 b27
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b252 : v 252 := u4x0 (d17041 v h) (neg2 b87) b348 b349
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b235 : ¬ v 235 := u5x1 (d17044 v h) b43 (neg2 b87) b348 b349
  have b125 : ¬ v 125 := u3x0 h.g24.c3280 (neg2 b87) b43
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b34 : v 34 := u14x0 (d19855 v h) b197 b233 b125 b235 b43 (neg2 b6) (neg2 b158) b75 b27 (neg2 b76) (neg2 b26) b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b318 : ¬ v 318 := u3x0 h.g49.c6902 (neg2 b189) b33
  have b78 : ¬ v 78 := u12x0 (d19768 v h) b235 b126 b198 b19 b43 b27 (neg2 b73) (neg2 b87) (neg2 b158) b81 b18
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u8x0 (d18718 v h) b78 (neg2 b6) b27 b43 b77 (neg2 b70) b106
  have b111 : v 111 := u5x1 (d16165 v h) b107 b27 b110 b106
  have b29 : v 29 := u5x1 h.g15.c1735 b27 b74 b75 (neg2 b80)
  have b247 : ¬ v 247 := u3x0 h.g32.c4066 (neg2 b80) b30
  have b211 : ¬ v 211 := u3x0 h.g30.c3834 (neg2 b80) b30
  have b175 : ¬ v 175 := u3x0 h.g27.c3602 (neg2 b80) b30
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b11 : v 11 := u6x5 (d7684 v h) (neg2 b79) b211 b247 b175 b30
  exact u14x14 (d19856 v h) b261 b317 (neg2 b11) b37 b10 b318 (neg2 b6) (neg2 b22) (neg2 b5) (neg2 b73) (neg2 b252) (neg2 b76) b275 (neg2 b70)

theorem d19859 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 43 ∨ v 19 ∨ v 266 ∨ ¬ v 252 ∨ ¬ v 156 ∨ ¬ v 76 ∨ v 71 ∨ ¬ v 26 ∨ v 275 ∨ v 4 ∨ v 72 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b2 : ¬ v 2 := u10x0 (d19850 v h) b122 (neg2 b43) (neg2 b252) (neg2 b156) (neg2 b76) (neg2 b26) b4 b74 b18
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d19860 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 34 ∨ ¬ v 43 ∨ ¬ v 6 ∨ v 30 ∨ ¬ v 22 ∨ v 75 ∨ ¬ v 87 ∨ v 27 ∨ ¬ v 76 ∨ v 71 ∨ ¬ v 26 ∨ v 349 ∨ v 275 ∨ v 72 ∨ v 348 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b252 : v 252 := u4x0 (d17041 v h) (neg2 b87) b348 b349
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b69 : v 69 := u15x3 (d19851 v h) b2 (neg2 b34) (neg2 b43) b30 b75 (neg2 b87) b27 b71 (neg2 b26) b349 b275 b72 b348 b74
  have b13 : v 13 := u4x3 (d16912 v h) b274 b275 (neg2 b252)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b23 : ¬ v 23 := u4x3 h.g0.c54 (neg2 b11) (neg2 b13) (neg2 b22)
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b251 : v 251 := u5x3 (d17307 v h) (neg2 b69) b14 (neg2 b252) b250
  exact u3x3 h.g32.c4090 (neg2 b251) (neg2 b76) b23

theorem d19861 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 27 ∨ ¬ v 76 ∨ v 71 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b252 : v 252 := u4x0 (d17041 v h) (neg2 b87) b348 b349
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b158 : v 158 := u10x0 (d19853 v h) (neg2 b156) (neg2 b76) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b6 : v 6 := u14x0 (d19854 v h) (neg2 b158) (neg2 b156) b27 (neg2 b76) b71 (neg2 b26) b349 (neg2 b189) b4 b72 b348 b74 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b43 : v 43 := u14x0 (d19858 v h) (neg2 b6) (neg2 b158) (neg2 b22) b75 (neg2 b87) b27 (neg2 b76) (neg2 b26) b349 (neg2 b189) b348 b74 b18
  have b34 : v 34 := u14x0 (d19859 v h) (neg2 b43) b19 b266 (neg2 b252) (neg2 b156) (neg2 b76) b71 (neg2 b26) b275 b4 b72 b74 b18
  have b2 : v 2 := u18x0 (d19860 v h) (neg2 b34) (neg2 b43) (neg2 b6) b30 (neg2 b22) b75 (neg2 b87) b27 (neg2 b76) b71 (neg2 b26) b349 b275 b72 b348 (neg2 b70) b74
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b122 : v 122 := u10x1 (d19850 v h) (neg2 b2) (neg2 b43) (neg2 b252) (neg2 b156) (neg2 b76) (neg2 b26) b4 b74 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  exact u6x6 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b120 b118

theorem d19862 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 34 ∨ v 43 ∨ v 6 ∨ v 27 ∨ ¬ v 76 ∨ v 71 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b156 : ¬ v 156 := u10x0 (d19861 v h) b27 (neg2 b76) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b120 : v 120 := u8x1 (d19805 v h) (neg2 b76) b156 b118 b4 b154 (neg2 b70) b18
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b75 : ¬ v 75 := u3x1 h.g23.c3245 (neg2 b120) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b35 : v 35 := u5x1 h.g37.c4745 b6 b158 b194 b230
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  have b161 : v 161 := u10x4 (d19724 v h) b6 b194 b230 (neg2 b76) (neg2 b163) (neg2 b38) (neg2 b22) b85 (neg2 b70)
  have b19 : ¬ v 19 := u4x0 h.g4.c408 (neg2 b22) (neg2 b35) (neg2 b38)
  have b42 : v 42 := u14x5 (d19734 v h) (neg2 b76) (neg2 b163) b190 b226 (neg2 b122) b118 (neg2 b38) (neg2 b22) b34 b4 b85 b74 b18
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b235 : ¬ v 235 := u5x1 (d17044 v h) b43 (neg2 b87) b348 b349
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  have b29 : ¬ v 29 := u8x0 (d18635 v h) b235 b199 (neg2 b42) b127 (neg2 b26) (neg2 b25) (neg2 b17)
  have b32 : v 32 := u5x4 h.g15.c1754 b27 b29 b30 b75
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b48 : ¬ v 48 := u4x3 h.g6.c545 (neg2 b26) (neg2 b32) (neg2 b42)
  exact u5x5 h.g44.c6253 b24 b127 b48 b199 b235

theorem d19863 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 43 ∨ v 6 ∨ v 27 ∨ ¬ v 76 ∨ v 71 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b156 : ¬ v 156 := u10x0 (d19861 v h) b27 (neg2 b76) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b73 : ¬ v 73 := u13x0 (d19862 v h) b34 b43 b6 b27 (neg2 b76) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b118 : v 118 := u6x5 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b120
  have b33 : ¬ v 33 := u10x1 (d19755 v h) (neg2 b76) b158 b228 b192 b120 b34 b4 b74 b18
  have b81 : v 81 := u2x1 h.g23.c3226 (neg2 b118)
  exact u2x2 (d7928 v h) (neg2 b81) b33

theorem d19864 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 6 ∨ v 156 ∨ ¬ v 76 ∨ v 71 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b22 : ¬ v 22 := u11x1 (d19801 v h) (neg2 b76) b158 b71 (neg2 b34) (neg2 b26) b4 b72 b41 b74 b18
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b69 : v 69 := u5x1 h.g12.c1374 b18 b22 b71 (neg2 b76)
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b107 : v 107 := u4x1 (d17356 v h) b106 b6 (neg2 b69)
  have b120 : v 120 := u8x1 (d19805 v h) (neg2 b76) b156 b118 b4 b154 (neg2 b70) b18
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  exact u3x3 h.g23.c3245 (neg2 b120) (neg2 b75) b18

theorem d19865 (v : Nat → Prop) (h : Inputs v) : v 118 ∨ ¬ v 43 ∨ v 34 ∨ v 6 ∨ v 156 ∨ ¬ v 76 ∨ v 71 ∨ v 4 ∨ v 72 ∨ v 85 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b118 : ¬ v 118 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b120 : v 120 := u8x1 (d19805 v h) (neg2 b76) b156 b118 b4 b154 (neg2 b70) b18
  have b75 : ¬ v 75 := u3x1 h.g23.c3245 (neg2 b120) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b69 : ¬ v 69 := u4x3 (d17356 v h) b106 b107 b6
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  exact u14x14 (d19734 v h) (neg2 b76) (neg2 b163) b190 b226 (neg2 b122) b42 b118 (neg2 b38) (neg2 b22) b34 b4 b85 b74 b18

theorem d19866 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ v 71 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ ¬ v 17 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b118 : v 118 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b81 : v 81 := u2x1 h.g23.c3226 (neg2 b118)
  have b69 : ¬ v 69 := u3x1 h.g23.c3228 (neg2 b118) b4
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  exact u7x7 (d15246 v h) (neg2 b33) b71 b72 b69 (neg2 b26) (neg2 b25) (neg2 b17)

theorem d19867 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 6 ∨ ¬ v 76 ∨ v 71 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b27 : v 27 := u10x1 (d19861 v h) (neg2 b156) (neg2 b76) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b69 : ¬ v 69 := u4x3 (d17356 v h) b106 b107 b6
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b51 : ¬ v 51 := u7x0 (d18433 v h) b72 b71 (neg2 b5) b69 (neg2 b26) (neg2 b27)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b43 : v 43 := u5x2 h.g37.c4715 b6 b122 b51 b230
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  exact u7x7 (d15736 v h) b71 b2 (neg2 b5) b42 (neg2 b43) b72 b69

theorem d19868 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 76 ∨ v 71 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b118 : ¬ v 118 := u7x0 (d19866 v h) b71 (neg2 b26) b4 b72 (neg2 b17) (neg2 b25)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b156 : ¬ v 156 := u10x0 (d19867 v h) b6 (neg2 b76) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b120 : v 120 := u8x1 (d19805 v h) (neg2 b76) b156 b118 b4 b154 (neg2 b70) b18
  have b34 : ¬ v 34 := u11x0 (d19864 v h) b6 b156 (neg2 b76) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b75 : ¬ v 75 := u3x1 h.g23.c3245 (neg2 b120) b18
  have b43 : ¬ v 43 := u12x1 (d19865 v h) b118 b34 b6 b156 (neg2 b76) b71 b4 b72 b85 b74 b18
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b27 : v 27 := u12x3 (d19863 v h) b34 b43 b6 (neg2 b76) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d19869 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 43 ∨ v 187 ∨ ¬ v 42 ∨ v 33 ∨ v 82 ∨ v 30 ∨ ¬ v 163 ∨ v 75 ∨ v 162 ∨ v 27 ∨ ¬ v 6 ∨ ¬ v 26 ∨ ¬ v 189 ∨ v 41 ∨ ¬ v 70 ∨ v 106 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b77 : ¬ v 77 := u4x2 (d17357 v h) b106 b107 b27
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b86 : ¬ v 86 := u5x1 (d17220 v h) b41 b188 b187 (neg2 b189)
  have b66 : ¬ v 66 := u4x0 (d17218 v h) b188 b187 (neg2 b189)
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b45 : v 45 := u5x1 h.g17.c2144 b41 b66 (neg2 b87) b68
  have b79 : ¬ v 79 := u7x0 (d18632 v h) b162 (neg2 b163) b160 b43 b27 b106
  have b29 : ¬ v 29 := u4x1 h.g6.c542 (neg2 b26) (neg2 b42) (neg2 b45)
  have b80 : v 80 := u7x1 (d18720 v h) b79 (neg2 b5) (neg2 b6) b27 b77 (neg2 b70)
  exact u5x5 h.g15.c1753 b27 b29 b30 b75 (neg2 b80)

theorem d19870 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 71 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b118 : ¬ v 118 := u7x0 (d19866 v h) b71 (neg2 b26) b4 b72 (neg2 b17) (neg2 b25)
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b6 : v 6 := u9x0 (d19868 v h) (neg2 b76) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b156 : ¬ v 156 := u10x0 (d19861 v h) b27 (neg2 b76) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b120 : v 120 := u8x1 (d19805 v h) (neg2 b76) b156 b118 b4 b154 (neg2 b70) b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b75 : ¬ v 75 := u3x1 h.g23.c3245 (neg2 b120) b18
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b34 : ¬ v 34 := u11x4 (d19801 v h) (neg2 b76) (neg2 b22) b158 b71 (neg2 b26) b4 b72 b41 b74 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  have b33 : ¬ v 33 := u4x2 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b38)
  have b42 : v 42 := u14x5 (d19734 v h) (neg2 b76) (neg2 b163) b190 b226 (neg2 b122) b118 (neg2 b38) (neg2 b22) b34 b4 b85 b74 b18
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b87 : ¬ v 87 := u17x0 (d19869 v h) b43 b187 (neg2 b42) b33 b82 b30 (neg2 b163) b75 b162 b27 (neg2 b6) (neg2 b26) (neg2 b189) b41 (neg2 b70) b106
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b29 : v 29 := u16x1 (d19725 v h) b75 b161 b228 b192 (neg2 b73) (neg2 b163) (neg2 b2) (neg2 b42) (neg2 b38) (neg2 b22) (neg2 b26) b4 b85 b74 b18
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  exact u20x20 (d19727 v h) b75 b45 b27 b21 b228 b192 b87 (neg2 b83) (neg2 b73) b158 (neg2 b2) (neg2 b42) (neg2 b38) (neg2 b22) b124 (neg2 b26) b4 b85 b74 b18

theorem d19871 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 6 ∨ v 76 ∨ v 71 ∨ ¬ v 26 ∨ v 275 ∨ v 72 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u6x1 (d19137 v h) b75 b76 (neg2 b26) b74 b18
  have b27 : v 27 := u7x2 (d18643 v h) b75 b6 (neg2 b25) b74 b76 (neg2 b3)
  have b69 : ¬ v 69 := u5x1 h.g11.c1138 b6 b74 b75 b76
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b51 : ¬ v 51 := u7x0 (d18433 v h) b72 b71 (neg2 b5) b69 (neg2 b26) (neg2 b27)
  have b43 : v 43 := u5x2 h.g37.c4715 b6 b122 b51 b230
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  exact u7x7 (d15736 v h) b71 b2 (neg2 b5) b42 (neg2 b43) b72 b69

theorem d19872 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 34 ∨ v 43 ∨ ¬ v 73 ∨ v 156 ∨ v 228 ∨ v 192 ∨ v 120 ∨ v 6 ∨ v 118 ∨ v 377 ∨ v 275 ∨ v 4 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b235 : ¬ v 235 := u5x1 (d17093 v h) b43 (neg2 b88) b376 b377
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b199 : v 199 := u5x3 h.g35.c4510 b18 b34 (neg2 b158) b235
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b5 : v 5 := u7x5 (d18845 v h) b6 (neg2 b115) b198 (neg2 b17) (neg2 b199) (neg2 b70)
  have b230 : v 230 := u5x4 h.g37.c4712 b6 b122 b43 (neg2 b199)
  have b2 : ¬ v 2 := u17x7 (d18641 v h) b122 (neg2 b158) b156 b228 b192 b120 b4 b154 b190 b226 (neg2 b5) b6 b43 (neg2 b70) b118 b18
  exact u3x3 (d17385 v h) b275 b2 (neg2 b230)

theorem d19873 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 43 ∨ ¬ v 22 ∨ v 27 ∨ ¬ v 75 ∨ v 6 ∨ v 76 ∨ v 118 ∨ ¬ v 26 ∨ v 377 ∨ v 275 ∨ v 4 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b73 : v 73 := u7x0 (d18630 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b158 : ¬ v 158 := u16x0 (d19872 v h) b34 b43 (neg2 b73) b156 b228 b192 b120 b6 b118 b377 b275 b4 b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b281 : ¬ v 281 := u3x0 h.g46.c6597 (neg2 b122) b18
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b35 : v 35 := u5x1 h.g37.c4763 b6 b43 b194 b230
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  have b19 : ¬ v 19 := u4x0 h.g4.c408 (neg2 b22) (neg2 b35) (neg2 b38)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b42 : ¬ v 42 := u17x1 (d18636 v h) b19 (neg2 b266) b281 (neg2 b261) (neg2 b75) (neg2 b26) (neg2 b2) b6 b43 b27 (neg2 b25) (neg2 b70) b74 b76 (neg2 b17) (neg2 b3)
  exact u10x10 (d18441 v h) (neg2 b261) b85 b42 b161 b120 b4 b160 (neg2 b70) b118 b18

theorem d19874 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 35 ∨ ¬ v 5 ∨ ¬ v 2 ∨ v 43 ∨ v 21 ∨ ¬ v 73 ∨ ¬ v 75 ∨ v 6 ∨ v 118 ∨ v 4 ∨ v 154 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b122 : v 122 := u17x0 (d18641 v h) (neg2 b158) b156 b228 b192 b120 b4 (neg2 b2) b154 b190 b226 (neg2 b5) b6 b43 (neg2 b70) b118 b18
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b281 : ¬ v 281 := u3x0 h.g46.c6597 (neg2 b122) b18
  have b267 : v 267 := u4x1 (d17366 v h) b266 (neg2 b122) b18
  have b194 : ¬ v 194 := u9x0 (d18665 v h) b21 (neg2 b73) (neg2 b75) b282 b338 b281 b337 b18
  have b208 : ¬ v 208 := u3x1 h.g45.c6483 (neg2 b267) b21
  have b230 : v 230 := u5x4 h.g37.c4763 b6 b35 b43 b194
  have b283 : ¬ v 283 := u2x0 h.g46.c6611 b208
  exact u6x6 (d13258 v h) b18 b281 (neg2 b230) b283 (neg2 b73) (neg2 b158)

theorem d19875 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 22 ∨ v 27 ∨ ¬ v 75 ∨ v 6 ∨ v 76 ∨ v 118 ∨ ¬ v 26 ∨ v 377 ∨ v 275 ∨ v 4 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b73 : v 73 := u7x0 (d18630 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b21 : ¬ v 21 := u8x0 (d18661 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b17) (neg2 b3)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b34 : v 34 := u15x0 (d19873 v h) b43 (neg2 b22) b27 (neg2 b75) b6 b76 b118 (neg2 b26) b377 b275 b4 b41 b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b2 : v 2 := u19x2 (d18658 v h) (neg2 b26) (neg2 b34) b156 b228 b192 b120 b154 b190 b226 b6 b43 b27 (neg2 b25) (neg2 b70) b74 b33 b76 (neg2 b3)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b5 : v 5 := u12x2 (d18624 v h) (neg2 b26) (neg2 b2) b6 b43 b27 (neg2 b25) b74 b118 b76 (neg2 b3) b18
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b158 : ¬ v 158 := u14x0 (d19874 v h) b35 (neg2 b5) (neg2 b2) b43 b21 (neg2 b73) (neg2 b75) b6 b118 b4 b154 (neg2 b70) b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b42 : v 42 := u15x0 (d18634 v h) b158 (neg2 b75) (neg2 b26) (neg2 b2) (neg2 b73) (neg2 b5) b6 b43 (neg2 b25) b74 b81 b76 (neg2 b3) b18
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b29 : ¬ v 29 := u8x0 (d18721 v h) (neg2 b42) b35 (neg2 b26) (neg2 b34) b43 b76 b74
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  exact u6x6 (d11343 v h) (neg2 b84) b250 b214 b178 b13 b39

theorem d19876 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 34 ∨ ¬ v 22 ∨ v 71 ∨ v 72 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b38 : v 38 := u5x2 h.g15.c1888 b34 (neg2 b81) b71 b72
  exact u4x4 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33) (neg2 b38)

theorem d19877 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 194 ∨ v 281 ∨ v 122 ∨ ¬ v 157 ∨ v 266 ∨ v 282 ∨ v 338 ∨ v 81 ∨ v 34 ∨ ¬ v 43 ∨ ¬ v 22 ∨ v 190 ∨ v 226 ∨ ¬ v 73 ∨ v 228 ∨ v 192 ∨ ¬ v 75 ∨ v 349 ∨ v 377 ∨ v 293 ∨ v 4 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b230 : ¬ v 230 := u9x0 (d12766 v h) b377 b349 b42 b293 b376 b348 b292 b101
  have b23 : ¬ v 23 := u13x4 (d19037 v h) b4 b122 b192 b228 b190 b226 (neg2 b22) b193 b229 (neg2 b17) (neg2 b3) (neg2 b70)
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b19 : v 19 := u12x9 (d18673 v h) b34 b281 b23 (neg2 b73) (neg2 b157) (neg2 b75) b266 b282 b338 b101 b81
  exact u4x4 h.g5.c436 (neg2 b19) (neg2 b22) (neg2 b43) (neg2 b46)

theorem d19878 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 34 ∨ ¬ v 43 ∨ v 21 ∨ ¬ v 73 ∨ v 27 ∨ ¬ v 75 ∨ v 71 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b81 : ¬ v 81 := u6x0 (d19876 v h) b34 (neg2 b22) b71 b72 (neg2 b17)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b76 : ¬ v 76 := u8x0 (d19870 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b118 : ¬ v 118 := u7x0 (d19866 v h) b71 (neg2 b26) b4 b72 (neg2 b17) (neg2 b25)
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b135 : ¬ v 135 := u2x0 h.g24.c3341 b84
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b136 : ¬ v 136 := u4x1 (d17128 v h) b82 b135 b134
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b194 : ¬ v 194 := u9x0 (d18665 v h) b21 (neg2 b73) (neg2 b75) b282 b338 b281 b337 b18
  have b42 : v 42 := u26x0 (d19877 v h) b194 b281 b122 (neg2 b157) b266 b282 b338 b81 b34 (neg2 b43) (neg2 b22) b190 b226 (neg2 b73) b228 b192 (neg2 b75) b349 b377 b293 b4 b41 (neg2 b17) (neg2 b3) b101
  have b2 : ¬ v 2 := u10x0 (d19778 v h) (neg2 b43) b27 b76 (neg2 b42) (neg2 b158) (neg2 b26) b72 b74 b18
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b23 : ¬ v 23 := u7x0 (d18448 v h) b230 b194 b122 (neg2 b22) (neg2 b17) (neg2 b3)
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b19 : v 19 := u12x9 (d18673 v h) b34 b281 b23 (neg2 b73) (neg2 b157) (neg2 b75) b266 b282 b338 b101 b81
  exact u4x4 h.g5.c436 (neg2 b19) (neg2 b22) (neg2 b43) (neg2 b46)

theorem d19879 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 27 ∨ v 6 ∨ v 71 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b118 : ¬ v 118 := u7x0 (d19866 v h) b71 (neg2 b26) b4 b72 (neg2 b17) (neg2 b25)
  have b76 : ¬ v 76 := u8x0 (d19870 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b75 : v 75 := u9x0 (d19871 v h) b6 b76 b71 (neg2 b26) b275 b72 b74 b18
  have b73 : v 73 := u7x0 (d18630 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b43 : v 43 := u14x0 (d19875 v h) (neg2 b22) b27 (neg2 b75) b6 b76 b118 (neg2 b26) b377 b275 b4 b41 b74 b18
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b21 : ¬ v 21 := u8x0 (d18661 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b17) (neg2 b3)
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b303 : ¬ v 303 := u2x1 (d16344 v h) (neg2 b189)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b158 : ¬ v 158 := u14x0 (d19878 v h) b34 (neg2 b43) b21 (neg2 b73) b27 (neg2 b75) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  have b35 : v 35 := u5x1 h.g37.c4745 b6 b158 b194 b230
  have b33 : ¬ v 33 := u4x2 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b38)
  have b19 : ¬ v 19 := u4x0 h.g4.c408 (neg2 b22) (neg2 b35) (neg2 b38)
  have b46 : ¬ v 46 := u4x3 h.g7.c632 (neg2 b35) (neg2 b38) (neg2 b43)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b162 : v 162 := u6x4 (d17173 v h) b19 (neg2 b73) (neg2 b163) b161 b160
  have b42 : v 42 := u10x2 (d18441 v h) (neg2 b261) b85 b161 b120 b4 b160 (neg2 b70) b118 b18
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b45 : v 45 := u5x1 (d17094 v h) (neg2 b244) (neg2 b88) b376 b377
  have b248 : ¬ v 248 := u5x0 (d17095 v h) b46 (neg2 b88) b376 b377
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b302 : ¬ v 302 := u3x0 h.g48.c6772 (neg2 b163) b5
  have b37 : ¬ v 37 := u4x1 h.g7.c631 (neg2 b35) (neg2 b43) (neg2 b45)
  have b66 : ¬ v 66 := u4x1 (d16957 v h) b248 b302 b303
  exact u5x5 h.g15.c1817 b33 b37 b66 b67 (neg2 b84)

theorem d19880 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 122 ∨ ¬ v 158 ∨ v 27 ∨ v 6 ∨ v 71 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b76 : ¬ v 76 := u8x0 (d19870 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b75 : v 75 := u9x0 (d19871 v h) b6 b76 b71 (neg2 b26) b275 b72 b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b34 : v 34 := u10x0 (d19879 v h) b27 b6 b71 (neg2 b26) b4 b72 b41 b74 b18
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b118 : ¬ v 118 := u7x0 (d19866 v h) b71 (neg2 b26) b4 b72 (neg2 b17) (neg2 b25)
  have b73 : v 73 := u7x0 (d18630 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b43 : v 43 := u14x0 (d19875 v h) (neg2 b22) b27 (neg2 b75) b6 b76 b118 (neg2 b26) b377 b275 b4 b41 b74 b18
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b42 : ¬ v 42 := u10x4 (d19778 v h) (neg2 b2) (neg2 b43) b27 b76 (neg2 b158) (neg2 b26) b72 b74 b18
  have b5 : v 5 := u13x0 (d18669 v h) b261 b72 (neg2 b75) (neg2 b158) (neg2 b26) (neg2 b2) b27 (neg2 b25) b74 b76 (neg2 b3) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b230 : ¬ v 230 := u9x0 (d12766 v h) b377 b349 b42 b293 b376 b348 b292 b101
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b274 : v 274 := u19x6 (d19792 v h) (neg2 b73) (neg2 b5) b122 b193 b229 (neg2 b157) (neg2 b2) (neg2 b43) b27 b76 b266 b71 (neg2 b34) (neg2 b26) b4 b72 b74 b18
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b153 : ¬ v 153 := u2x1 (d12943 v h) (neg2 b274)
  have b10 : v 10 := u3x1 (d12729 v h) (neg2 b172) b261
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  have b69 : ¬ v 69 := u5x1 h.g11.c1144 b6 b74 b14 b76
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  have b55 : v 55 := u4x0 (d19539 v h) b13 b153 b39
  have b50 : ¬ v 50 := u4x2 h.g6.c572 (neg2 b26) (neg2 b31) (neg2 b55)
  have b54 : ¬ v 54 := u4x2 h.g8.c726 (neg2 b46) (neg2 b47) (neg2 b55)
  exact u5x5 h.g19.c2511 b50 b69 b54 b71 b72

theorem d19881 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 158 ∨ ¬ v 34 ∨ ¬ v 43 ∨ v 12 ∨ v 190 ∨ v 27 ∨ ¬ v 75 ∨ v 76 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b42 : ¬ v 42 := u14x4 (d19781 v h) b156 b2 b27 b76 (neg2 b158) b33 (neg2 b34) (neg2 b26) b4 b41 (neg2 b3) b101 b74
  have b5 : v 5 := u10x0 (d18568 v h) b42 (neg2 b34) b2 b4 (neg2 b26) (neg2 b25) b106 b33 b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  exact u19x19 (d19809 v h) b12 b194 b230 b193 b229 (neg2 b5) b68 b2 (neg2 b43) b27 b76 (neg2 b34) (neg2 b26) b4 b72 (neg2 b3) (neg2 b25) (neg2 b70) b74

theorem d19882 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 27 ∨ v 6 ∨ v 71 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b34 : v 34 := u10x0 (d19879 v h) b27 b6 b71 (neg2 b26) b4 b72 b41 b74 b18
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b118 : ¬ v 118 := u7x0 (d19866 v h) b71 (neg2 b26) b4 b72 (neg2 b17) (neg2 b25)
  have b76 : ¬ v 76 := u8x0 (d19870 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b75 : v 75 := u9x0 (d19871 v h) b6 b76 b71 (neg2 b26) b275 b72 b74 b18
  have b73 : v 73 := u7x0 (d18630 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b43 : v 43 := u14x0 (d19875 v h) (neg2 b22) b27 (neg2 b75) b6 b76 b118 (neg2 b26) b377 b275 b4 b41 b74 b18
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b2 : v 2 := u15x0 (d19881 v h) (neg2 b158) (neg2 b34) (neg2 b43) b12 b190 b27 (neg2 b75) b76 (neg2 b26) b4 b72 b41 b74 b18
  have b42 : ¬ v 42 := u10x4 (d19778 v h) (neg2 b2) (neg2 b43) b27 b76 (neg2 b158) (neg2 b26) b72 b74 b18
  have b122 : v 122 := u12x1 (d19880 v h) (neg2 b2) (neg2 b158) b27 b6 b71 (neg2 b26) b4 b72 b41 b74 b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  exact u6x6 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b120 b118

theorem d19883 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 84 ∨ ¬ v 163 ∨ ¬ v 2 ∨ v 127 ∨ v 374 ∨ ¬ v 34 ∨ ¬ v 43 ∨ v 6 ∨ ¬ v 189 ∨ v 41 ∨ v 101 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b230 : ¬ v 230 := u9x0 (d12766 v h) b377 b349 b42 b293 b376 b348 b292 b101
  have b235 : ¬ v 235 := u5x1 (d17087 v h) b35 (neg2 b84) b374 b373
  have b194 : v 194 := u5x3 h.g37.c4754 b6 b35 (neg2 b163) b230
  exact u5x5 h.g35.c4468 b18 b127 b42 (neg2 b194) b235

theorem d19884 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 6 ∨ v 71 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b76 : ¬ v 76 := u8x0 (d19870 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b75 : v 75 := u9x0 (d19871 v h) b6 b76 b71 (neg2 b26) b275 b72 b74 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b118 : ¬ v 118 := u7x0 (d19866 v h) b71 (neg2 b26) b4 b72 (neg2 b17) (neg2 b25)
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b73 : v 73 := u7x0 (d18630 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b21 : ¬ v 21 := u8x0 (d18661 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b17) (neg2 b3)
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b43 : v 43 := u14x0 (d19875 v h) (neg2 b22) b27 (neg2 b75) b6 b76 b118 (neg2 b26) b377 b275 b4 b41 b74 b18
  have b34 : v 34 := u10x0 (d19879 v h) b27 b6 b71 (neg2 b26) b4 b72 b41 b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b374 : ¬ v 374 := u3x0 h.g55.c7366 (neg2 b189) b33
  have b158 : ¬ v 158 := u10x0 (d19882 v h) b27 b6 b71 (neg2 b26) b4 b72 b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b5 : ¬ v 5 := u13x0 (d19883 v h) (neg2 b84) (neg2 b163) (neg2 b2) b127 b374 (neg2 b34) (neg2 b43) b6 (neg2 b189) b41 b101 b18
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b243 : v 243 := u5x3 (d17289 v h) b10 (neg2 b70) (neg2 b244) b242
  exact u3x3 h.g32.c4042 (neg2 b243) (neg2 b84) b37

theorem d19885 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 34 ∨ v 43 ∨ ¬ v 27 ∨ v 156 ∨ v 228 ∨ v 192 ∨ v 120 ∨ v 6 ∨ v 76 ∨ v 118 ∨ ¬ v 26 ∨ ¬ v 189 ∨ v 4 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b73 : ¬ v 73 := u16x3 (d19872 v h) (neg2 b158) b34 b43 b156 b228 b192 b120 b6 b118 b377 b275 b4 b41 b74 b18
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b2 : ¬ v 2 := u11x0 (d18442 v h) (neg2 b157) b266 b73 (neg2 b26) b19 b6 (neg2 b27) (neg2 b70) b74 b76
  have b235 : ¬ v 235 := u5x1 (d17093 v h) b43 (neg2 b88) b376 b377
  have b230 : ¬ v 230 := u7x0 (d10106 v h) (neg2 b189) b33 b345 b317 b373 b34
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u5x3 h.g35.c4510 b18 b34 (neg2 b158) b235
  exact u5x5 h.g37.c4712 b6 b122 b43 (neg2 b199) b230

theorem d19886 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 43 ∨ ¬ v 27 ∨ ¬ v 75 ∨ v 6 ∨ v 76 ∨ v 118 ∨ ¬ v 26 ∨ ¬ v 189 ∨ v 4 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b158 : ¬ v 158 := u17x0 (d19885 v h) b34 b43 (neg2 b27) b156 b228 b192 b120 b6 b76 b118 (neg2 b26) (neg2 b189) b4 b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b42 : v 42 := u10x2 (d18441 v h) (neg2 b261) b85 b161 b120 b4 b160 (neg2 b70) b118 b18
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b162 : v 162 := u5x3 (d17169 v h) b85 (neg2 b163) b161 b160
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b73 : ¬ v 73 := u15x6 (d18445 v h) b158 b34 (neg2 b13) b5 (neg2 b2) b43 (neg2 b75) b4 b19 b6 (neg2 b70) b118 (neg2 b3) b18
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  exact u5x5 h.g18.c2256 b43 b73 b74 b47 (neg2 b88)

theorem d19887 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 34 ∨ v 43 ∨ v 125 ∨ v 233 ∨ v 197 ∨ ¬ v 27 ∨ v 156 ∨ v 6 ∨ v 76 ∨ ¬ v 26 ∨ v 377 ∨ v 4 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b235 : ¬ v 235 := u5x1 (d17093 v h) b43 (neg2 b88) b376 b377
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b73 : ¬ v 73 := u12x6 (d18484 v h) (neg2 b88) (neg2 b158) b233 b197 b125 b43 b124 b196 b19 b81 b18
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b2 : ¬ v 2 := u11x0 (d18442 v h) (neg2 b157) b266 b73 (neg2 b26) b19 b6 (neg2 b27) (neg2 b70) b74 b76
  have b42 : ¬ v 42 := u7x1 (d18606 v h) b73 b35 (neg2 b34) b43 b74 b76
  have b199 : v 199 := u5x3 h.g35.c4456 b18 b127 (neg2 b158) b235
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  exact u9x9 (d18417 v h) (neg2 b199) b376 b348 b320 b42 b85 b43 b122 b6

theorem d19888 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 27 ∨ ¬ v 75 ∨ v 6 ∨ v 76 ∨ v 118 ∨ ¬ v 26 ∨ ¬ v 189 ∨ v 4 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b34 : v 34 := u13x0 (d19886 v h) b43 (neg2 b27) (neg2 b75) b6 b76 b118 (neg2 b26) (neg2 b189) b4 b41 b74 b18
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b158 : ¬ v 158 := u16x0 (d19887 v h) (neg2 b34) b43 b125 b233 b197 (neg2 b27) b156 b6 b76 (neg2 b26) b377 b4 b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  exact u7x7 (d12483 v h) (neg2 b84) b35 b197 b161 b160 b196 b5

theorem d19889 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 122 ∨ v 193 ∨ v 229 ∨ ¬ v 157 ∨ v 266 ∨ v 163 ∨ v 233 ∨ ¬ v 27 ∨ v 228 ∨ v 192 ∨ v 6 ∨ v 76 ∨ v 71 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b73 : v 73 := u11x3 (d18442 v h) (neg2 b2) (neg2 b157) b266 (neg2 b26) b19 b6 (neg2 b27) (neg2 b70) b74 b76
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b23 : v 23 := u14x1 (d18449 v h) (neg2 b2) (neg2 b157) b266 b163 (neg2 b73) b233 (neg2 b26) b19 b6 (neg2 b27) (neg2 b70) b74 b76
  exact u13x13 (d19037 v h) b4 b122 b192 b228 (neg2 b23) b190 b226 (neg2 b22) b193 b229 (neg2 b17) (neg2 b3) (neg2 b70)

theorem d19890 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 45 ∨ v 194 ∨ v 34 ∨ ¬ v 11 ∨ v 226 ∨ v 190 ∨ v 122 ∨ ¬ v 157 ∨ v 266 ∨ v 282 ∨ v 338 ∨ v 42 ∨ ¬ v 43 ∨ ¬ v 75 ∨ v 71 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b230 : ¬ v 230 := u9x0 (d12766 v h) b377 b349 b42 b293 b376 b348 b292 b101
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b81 : ¬ v 81 := u6x0 (d19876 v h) b34 (neg2 b22) b71 b72 (neg2 b17)
  have b281 : v 281 := u26x2 (d19877 v h) b42 b194 b122 (neg2 b157) b266 b282 b338 b81 b34 (neg2 b43) (neg2 b22) b190 b226 (neg2 b73) b228 b192 (neg2 b75) b349 b377 b293 b4 b41 (neg2 b17) (neg2 b3) b101
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b136 : v 136 := u2x1 h.g46.c6595 (neg2 b281)
  have b9 : ¬ v 9 := u4x0 h.g1.c135 (neg2 b11) (neg2 b45) (neg2 b46)
  exact u2x2 (d8050 v h) (neg2 b136) b9

theorem d19891 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 6 ∨ v 71 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b76 : ¬ v 76 := u8x0 (d19870 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b75 : v 75 := u9x0 (d19871 v h) b6 b76 b71 (neg2 b26) b275 b72 b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b27 : v 27 := u9x0 (d19884 v h) b6 b71 (neg2 b26) b4 b72 b41 b74 b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b118 : ¬ v 118 := u7x0 (d19866 v h) b71 (neg2 b26) b4 b72 (neg2 b17) (neg2 b25)
  have b43 : v 43 := u12x0 (d19888 v h) (neg2 b27) (neg2 b75) b6 b76 b118 (neg2 b26) (neg2 b189) b4 b41 b74 b18
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b261 : ¬ v 261 := u10x0 (d18441 v h) b85 b42 b161 b120 b4 b160 (neg2 b70) b118 b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b2 : ¬ v 2 := u19x0 (d19889 v h) b122 b193 b229 (neg2 b157) b266 b163 b233 (neg2 b27) b228 b192 b6 b76 b71 (neg2 b26) b4 b72 b74 b18
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b50 : v 50 := u4x1 (d19498 v h) b34 (neg2 b158) b2
  have b194 : ¬ v 194 := u4x0 (d19501 v h) b34 b2 (neg2 b158)
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  have b73 : ¬ v 73 := u21x0 (d19890 v h) (neg2 b45) b194 b34 (neg2 b11) b226 b190 b122 (neg2 b157) b266 b282 b338 b42 (neg2 b43) (neg2 b75) b71 b4 b72 b41 b74 b18
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  exact u11x11 (d18463 v h) b67 b68 (neg2 b88) b41 (neg2 b43) b66 b49 b73 b74 b33 b76

theorem d19892 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 71 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b76 : ¬ v 76 := u8x0 (d19870 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b118 : ¬ v 118 := u7x0 (d19866 v h) b71 (neg2 b26) b4 b72 (neg2 b17) (neg2 b25)
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b75 : v 75 := u9x0 (d19871 v h) b6 b76 b71 (neg2 b26) b275 b72 b74 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b27 : v 27 := u9x0 (d19884 v h) b6 b71 (neg2 b26) b4 b72 b41 b74 b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b43 : v 43 := u12x0 (d19888 v h) (neg2 b27) (neg2 b75) b6 b76 b118 (neg2 b26) (neg2 b189) b4 b41 b74 b18
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b230 : ¬ v 230 := u9x0 (d12766 v h) b377 b349 b42 b293 b376 b348 b292 b101
  have b261 : ¬ v 261 := u10x0 (d18441 v h) b85 b42 b161 b120 b4 b160 (neg2 b70) b118 b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b256 : v 256 := u4x0 (d17090 v h) (neg2 b88) b376 b377
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b2 : ¬ v 2 := u19x0 (d19889 v h) b122 b193 b229 (neg2 b157) b266 b163 b233 (neg2 b27) b228 b192 b6 b76 b71 (neg2 b26) b4 b72 b74 b18
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b15 : v 15 := u4x3 (d16909 v h) b274 b275 (neg2 b256)
  have b34 : v 34 := u9x0 (d19891 v h) b6 b71 (neg2 b26) b4 b72 b41 b74 b18
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b5 : v 5 := u10x0 (d18568 v h) b42 (neg2 b34) b2 b4 (neg2 b26) (neg2 b25) b106 b33 b18
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b48 : ¬ v 48 := u4x3 h.g1.c130 (neg2 b5) (neg2 b15) (neg2 b43)
  have b12 : v 12 := u5x0 h.g41.c5522 b122 b46 b194 b230
  have b16 : v 16 := u5x0 h.g44.c6172 b122 b48 b194 b230
  exact u4x4 h.g0.c27 (neg2 b11) (neg2 b15) (neg2 b12) (neg2 b16)

theorem d19893 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 45 ∨ v 12 ∨ ¬ v 244 ∨ v 230 ∨ ¬ v 11 ∨ ¬ v 29 ∨ v 2 ∨ v 75 ∨ v 76 ∨ ¬ v 26 ∨ v 331 ∨ ¬ v 25 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b50 : v 50 := u4x1 (d19498 v h) b34 (neg2 b158) b2
  have b194 : ¬ v 194 := u4x0 (d19501 v h) b34 b2 (neg2 b158)
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  have b53 : ¬ v 53 := u4x3 h.g6.c570 (neg2 b26) (neg2 b29) (neg2 b50)
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b51 : v 51 := u5x0 h.g19.c2628 b53 b74 b75 b76
  have b9 : ¬ v 9 := u4x0 h.g1.c135 (neg2 b11) (neg2 b45) (neg2 b46)
  have b54 : ¬ v 54 := u4x3 h.g1.c156 (neg2 b5) (neg2 b11) (neg2 b51)
  have b68 : ¬ v 68 := u4x3 (d14408 v h) b9 b34 b2
  have b67 : ¬ v 67 := u5x2 (d17010 v h) (neg2 b244) b9 b330 b331
  exact u5x5 h.g19.c2484 b49 b53 b54 b67 b68

theorem d19894 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 244 ∨ v 230 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 6 ∨ v 76 ∨ ¬ v 26 ∨ v 331 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b29 : v 29 := u5x1 h.g15.c1734 b27 b74 b75 b76
  have b2 : ¬ v 2 := u6x1 (d19137 v h) b75 b76 (neg2 b26) b74 b18
  have b42 : ¬ v 42 := u7x1 (d18583 v h) b75 (neg2 b26) b43 b27 b74 b76
  have b45 : v 45 := u5x1 h.g18.c2303 b43 b74 b75 b76
  have b34 : v 34 := u14x0 (d19893 v h) (neg2 b45) b12 (neg2 b244) b230 (neg2 b11) (neg2 b29) b2 b75 b76 (neg2 b26) b331 (neg2 b25) b74
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  exact u13x13 (d18581 v h) b42 (neg2 b34) b2 (neg2 b26) (neg2 b6) b43 b27 (neg2 b25) b74 b33 b76 (neg2 b3) b18

theorem d19895 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 6 ∨ v 76 ∨ v 71 ∨ ¬ v 26 ∨ v 331 ∨ v 275 ∨ v 4 ∨ v 72 ∨ v 154 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u6x1 (d19137 v h) b75 b76 (neg2 b26) b74 b18
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b43 : v 43 := u11x0 (d19894 v h) (neg2 b244) b230 (neg2 b11) b75 (neg2 b6) b76 (neg2 b26) b331 b74 b18
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b194 : v 194 := u5x3 h.g41.c5522 b12 b122 b46 b230
  have b34 : v 34 := u4x1 (d19501 v h) (neg2 b194) b2 (neg2 b158)
  have b35 : v 35 := u8x2 (d19779 v h) b75 b30 b27 b76 (neg2 b34) (neg2 b26) b74
  have b42 : ¬ v 42 := u7x0 (d19198 v h) (neg2 b35) b75 (neg2 b34) b76 (neg2 b26) b74
  have b69 : v 69 := u7x5 (d16532 v h) (neg2 b43) (neg2 b5) b72 (neg2 b34) (neg2 b35) b71
  exact u18x18 (d19795 v h) b75 (neg2 b69) (neg2 b5) (neg2 b11) b2 (neg2 b43) b27 b76 b42 (neg2 b158) (neg2 b34) (neg2 b26) b4 b154 (neg2 b3) (neg2 b25) (neg2 b70) b74

theorem d19896 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 34 ∨ v 43 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 76 ∨ v 71 ∨ ¬ v 26 ∨ v 72 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b73 : v 73 := u11x0 (d18528 v h) (neg2 b2) (neg2 b26) (neg2 b6) b43 b27 (neg2 b25) b74 b76 (neg2 b3) b18
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b81 : ¬ v 81 := u6x0 (d19876 v h) b34 (neg2 b22) b71 b72 (neg2 b17)
  have b5 : ¬ v 5 := u13x1 (d18557 v h) b34 (neg2 b2) (neg2 b26) (neg2 b6) b43 b27 (neg2 b25) b74 b81 b76 (neg2 b3) b18
  have b42 : v 42 := u12x0 (d18550 v h) b34 (neg2 b75) (neg2 b73) (neg2 b26) b19 b43 (neg2 b25) b101 b81 (neg2 b3) b18
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b29 : ¬ v 29 := u8x1 (d18547 v h) (neg2 b42) (neg2 b13) (neg2 b2) (neg2 b26) b43 b74 b76
  exact u5x5 h.g15.c1740 b27 b29 b74 b31 b76

theorem d19897 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 43 ∨ v 71 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b6 : v 6 := u8x0 (d19892 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b331 : ¬ v 331 := u2x1 (d16345 v h) (neg2 b189)
  have b76 : ¬ v 76 := u8x0 (d19870 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b75 : v 75 := u12x0 (d19895 v h) (neg2 b6) b76 b71 (neg2 b26) b331 b275 b4 b72 b154 b74 b18
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b2 : ¬ v 2 := u11x0 (d19896 v h) b34 b43 (neg2 b75) (neg2 b6) b76 b71 (neg2 b26) b72 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b50 : v 50 := u4x1 (d19498 v h) b34 (neg2 b158) b2
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b235 : ¬ v 235 := u5x1 (d17093 v h) b43 (neg2 b88) b376 b377
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b45 : v 45 := u5x1 (d17094 v h) (neg2 b244) (neg2 b88) b376 b377
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b199 : v 199 := u5x3 h.g35.c4510 b18 b34 (neg2 b158) b235
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b196 : v 196 := u5x1 (d17225 v h) b89 (neg2 b199) b198 b197
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b78 : ¬ v 78 := u3x1 h.g28.c3735 (neg2 b196) b27
  have b86 : ¬ v 86 := u3x1 h.g28.c3737 (neg2 b196) b43
  have b29 : ¬ v 29 := u4x1 h.g6.c570 (neg2 b26) (neg2 b50) (neg2 b53)
  have b42 : ¬ v 42 := u4x0 h.g8.c710 (neg2 b45) (neg2 b50) (neg2 b53)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b79 : ¬ v 79 := u5x3 h.g15.c1737 b27 b29 b74 b76
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b107 : v 107 := u5x0 (d16165 v h) b111 b27 b110 b106
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b73 : ¬ v 73 := u12x3 (d18550 v h) b42 b34 (neg2 b75) (neg2 b26) b19 b43 (neg2 b25) b101 b81 (neg2 b3) b18
  exact u16x16 (d18594 v h) b73 b125 b345 b266 b86 b82 (neg2 b6) b43 b27 (neg2 b25) (neg2 b70) b74 b81 b76 (neg2 b17) (neg2 b3)

theorem d19898 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 34 ∨ v 43 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 76 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 154 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b5 : v 5 := u13x0 (d18669 v h) b261 b72 (neg2 b75) (neg2 b158) (neg2 b26) (neg2 b2) b27 (neg2 b25) b74 b76 (neg2 b3) b18
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b42 : v 42 := u13x0 (d18561 v h) (neg2 b5) (neg2 b2) (neg2 b26) (neg2 b6) b43 b27 (neg2 b25) b74 b81 b76 (neg2 b3) b18
  have b29 : ¬ v 29 := u8x0 (d18721 v h) (neg2 b42) b35 (neg2 b26) (neg2 b34) b43 b76 b74
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  have b47 : ¬ v 47 := u4x3 h.g6.c544 (neg2 b26) (neg2 b31) (neg2 b42)
  have b37 : v 37 := u5x1 h.g16.c1984 b35 b74 b39 b76
  have b45 : v 45 := u5x1 h.g18.c2310 b43 b74 b47 (neg2 b88)
  exact u4x4 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b42) (neg2 b45)

theorem d19899 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 84 ∨ ¬ v 2 ∨ ¬ v 34 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  exact u6x6 (d11343 v h) (neg2 b84) b250 b214 b178 b13 b39

theorem d19900 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 29 ∨ ¬ v 2 ∨ ¬ v 34 ∨ v 43 ∨ v 76 ∨ ¬ v 26 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : v 35 := u8x2 (d18721 v h) (neg2 b29) (neg2 b42) (neg2 b26) (neg2 b34) b43 b76 b74
  have b13 : ¬ v 13 := u8x2 (d18547 v h) (neg2 b42) (neg2 b29) (neg2 b2) (neg2 b26) b43 b74 b76
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  exact u4x4 (d7877 v h) b76 b74 b13 b5

theorem d19901 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 43 ∨ v 71 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b34 : v 34 := u9x0 (d19897 v h) b43 b71 (neg2 b26) b4 b72 b41 b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b331 : ¬ v 331 := u2x1 (d16345 v h) (neg2 b189)
  have b76 : ¬ v 76 := u8x0 (d19870 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b6 : v 6 := u8x0 (d19892 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b75 : v 75 := u12x0 (d19895 v h) (neg2 b6) b76 b71 (neg2 b26) b331 b275 b4 b72 b154 b74 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b118 : ¬ v 118 := u7x0 (d19866 v h) b71 (neg2 b26) b4 b72 (neg2 b17) (neg2 b25)
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b73 : v 73 := u11x0 (d18528 v h) (neg2 b2) (neg2 b26) (neg2 b6) b43 b27 (neg2 b25) b74 b76 (neg2 b3) b18
  have b158 : ¬ v 158 := u13x0 (d19898 v h) (neg2 b2) (neg2 b34) b43 (neg2 b75) (neg2 b6) b76 (neg2 b26) b4 b72 b154 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b281 : ¬ v 281 := u3x0 h.g46.c6597 (neg2 b122) b18
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b31 : ¬ v 31 := u8x0 (d19899 v h) (neg2 b84) (neg2 b2) (neg2 b34) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b70)
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b194 : ¬ v 194 := u9x0 (d18665 v h) b21 (neg2 b73) (neg2 b75) b282 b338 b281 b337 b18
  have b42 : ¬ v 42 := u8x0 (d19900 v h) (neg2 b29) (neg2 b2) (neg2 b34) b43 b76 (neg2 b26) b74
  have b230 : v 230 := u5x4 h.g40.c5233 b10 b37 b158 b194
  exact u9x9 (d12766 v h) (neg2 b230) b377 b349 b42 b293 b376 b348 b292 b101

theorem d19902 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 71 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b331 : ¬ v 331 := u2x1 (d16345 v h) (neg2 b189)
  have b76 : ¬ v 76 := u8x0 (d19870 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b6 : v 6 := u8x0 (d19892 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b75 : v 75 := u12x0 (d19895 v h) (neg2 b6) b76 b71 (neg2 b26) b331 b275 b4 b72 b154 b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b34 : v 34 := u9x0 (d19897 v h) b43 b71 (neg2 b26) b4 b72 b41 b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b2 : ¬ v 2 := u9x0 (d19901 v h) b43 b71 (neg2 b26) b4 b72 b41 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b42 : v 42 := u13x0 (d18581 v h) (neg2 b34) b2 (neg2 b26) (neg2 b6) b43 b27 (neg2 b25) b74 b33 b76 (neg2 b3) b18
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : ¬ v 158 := u14x5 (d19781 v h) b156 b2 b27 b76 (neg2 b42) b33 (neg2 b34) (neg2 b26) b4 b41 (neg2 b3) b101 b74
  exact u2x2 (d12718 v h) b261 b158

theorem d19903 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 2 ∨ v 34 ∨ v 71 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b43 : v 43 := u8x0 (d19902 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b331 : ¬ v 331 := u2x1 (d16345 v h) (neg2 b189)
  have b76 : ¬ v 76 := u8x0 (d19870 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b6 : v 6 := u8x0 (d19892 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b75 : v 75 := u12x0 (d19895 v h) (neg2 b6) b76 b71 (neg2 b26) b331 b275 b4 b72 b154 b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b118 : ¬ v 118 := u7x0 (d19866 v h) b71 (neg2 b26) b4 b72 (neg2 b17) (neg2 b25)
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b42 : ¬ v 42 := u10x4 (d19778 v h) (neg2 b2) (neg2 b43) b27 b76 (neg2 b158) (neg2 b26) b72 b74 b18
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b230 : ¬ v 230 := u9x0 (d12766 v h) b377 b349 b42 b293 b376 b348 b292 b101
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b73 : v 73 := u17x0 (d18670 v h) b178 b193 b122 (neg2 b157) b192 (neg2 b158) (neg2 b26) (neg2 b2) (neg2 b6) (neg2 b43) b27 (neg2 b25) b101 b74 b76 (neg2 b3)
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b21 : v 21 := u14x3 (d19878 v h) (neg2 b158) b34 (neg2 b43) (neg2 b73) b27 (neg2 b75) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  exact u4x4 h.g5.c443 (neg2 b21) (neg2 b22) (neg2 b45) (neg2 b46)

theorem d19904 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 163 ∨ v 365 ∨ v 309 ∨ v 337 ∨ ¬ v 2 ∨ ¬ v 43 ∨ v 19 ∨ v 27 ∨ v 76 ∨ ¬ v 26 ∨ v 275 ∨ ¬ v 17 ∨ ¬ v 25 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b235 : ¬ v 235 := u4x3 (d16911 v h) b274 b275 b5
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b199 : v 199 := u8x2 (d18635 v h) (neg2 b29) b235 (neg2 b42) b127 (neg2 b26) (neg2 b25) (neg2 b17)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  exact u12x12 (d9773 v h) b21 (neg2 b244) b311 b367 b339 b365 b309 b337 b310 b338 b366 b5

theorem d19905 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 34 ∨ v 71 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b43 : v 43 := u8x0 (d19902 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b6 : v 6 := u8x0 (d19892 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b331 : ¬ v 331 := u2x1 (d16345 v h) (neg2 b189)
  have b76 : ¬ v 76 := u8x0 (d19870 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b75 : v 75 := u12x0 (d19895 v h) (neg2 b6) b76 b71 (neg2 b26) b331 b275 b4 b72 b154 b74 b18
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b118 : ¬ v 118 := u7x0 (d19866 v h) b71 (neg2 b26) b4 b72 (neg2 b17) (neg2 b25)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b158 : ¬ v 158 := u10x0 (d19903 v h) (neg2 b2) b34 b71 (neg2 b26) b4 b72 b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b365 : ¬ v 365 := u3x0 h.g54.c7293 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b42 : ¬ v 42 := u15x0 (d19904 v h) (neg2 b163) b365 b309 b337 (neg2 b2) (neg2 b43) b19 b27 b76 (neg2 b26) b275 (neg2 b17) (neg2 b25) b74
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : v 160 := u10x6 (d18441 v h) (neg2 b261) b85 b42 b161 b120 b4 (neg2 b70) b118 b18
  exact u2x2 h.g26.c3499 (neg2 b160) b86

theorem d19906 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 71 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b43 : v 43 := u8x0 (d19902 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b331 : ¬ v 331 := u2x1 (d16345 v h) (neg2 b189)
  have b76 : ¬ v 76 := u8x0 (d19870 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b6 : v 6 := u8x0 (d19892 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b75 : v 75 := u12x0 (d19895 v h) (neg2 b6) b76 b71 (neg2 b26) b331 b275 b4 b72 b154 b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b2 : ¬ v 2 := u9x0 (d19905 v h) b34 b71 (neg2 b26) b4 b72 b41 b74 b18
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b50 : v 50 := u4x1 (d19498 v h) b34 (neg2 b158) b2
  have b194 : ¬ v 194 := u4x0 (d19501 v h) b34 b2 (neg2 b158)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b45 : v 45 := u5x1 (d17094 v h) (neg2 b244) (neg2 b88) b376 b377
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b42 : ¬ v 42 := u4x0 h.g8.c710 (neg2 b45) (neg2 b50) (neg2 b53)
  have b73 : ¬ v 73 := u21x0 (d19890 v h) (neg2 b45) b194 b34 (neg2 b11) b226 b190 b122 (neg2 b157) b266 b282 b338 b42 (neg2 b43) (neg2 b75) b71 b4 b72 b41 b74 b18
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  exact u11x11 (d18463 v h) b67 b68 (neg2 b88) b41 (neg2 b43) b66 b49 b73 b74 b33 b76

theorem d19907 (v : Nat → Prop) (h : Inputs v) : v 122 ∨ ¬ v 2 ∨ v 71 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : ¬ v 122 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b34 : v 34 := u8x0 (d19906 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b43 : v 43 := u8x0 (d19902 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b331 : ¬ v 331 := u2x1 (d16345 v h) (neg2 b189)
  have b76 : ¬ v 76 := u8x0 (d19870 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b6 : v 6 := u8x0 (d19892 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b75 : v 75 := u12x0 (d19895 v h) (neg2 b6) b76 b71 (neg2 b26) b331 b275 b4 b72 b154 b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b303 : ¬ v 303 := u2x1 (d16344 v h) (neg2 b189)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b5 : v 5 := u13x0 (d18669 v h) b261 b72 (neg2 b75) (neg2 b158) (neg2 b26) (neg2 b2) b27 (neg2 b25) b74 b76 (neg2 b3) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b42 : ¬ v 42 := u10x4 (d19778 v h) (neg2 b2) (neg2 b43) b27 b76 (neg2 b158) (neg2 b26) b72 b74 b18
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b230 : ¬ v 230 := u9x0 (d12766 v h) b377 b349 b42 b293 b376 b348 b292 b101
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b256 : v 256 := u4x0 (d17090 v h) (neg2 b88) b376 b377
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b73 : v 73 := u17x0 (d18670 v h) b178 b193 b122 (neg2 b157) b192 (neg2 b158) (neg2 b26) (neg2 b2) (neg2 b6) (neg2 b43) b27 (neg2 b25) b101 b74 b76 (neg2 b3)
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b274 : v 274 := u19x6 (d19792 v h) (neg2 b73) (neg2 b5) b122 b193 b229 (neg2 b157) (neg2 b2) (neg2 b43) b27 b76 b266 b71 (neg2 b34) (neg2 b26) b4 b72 b74 b18
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b330 : ¬ v 330 := u3x0 (d12740 v h) (neg2 b274) b261
  have b15 : ¬ v 15 := u8x0 (d19791 v h) (neg2 b6) b194 b230 (neg2 b5) (neg2 b2) (neg2 b43) (neg2 b34)
  have b9 : ¬ v 9 := u7x0 (d18672 v h) b194 b230 (neg2 b5) b122 (neg2 b6) (neg2 b43)
  have b10 : v 10 := u3x1 (d12729 v h) (neg2 b172) b261
  have b302 : ¬ v 302 := u3x0 h.g48.c6774 (neg2 b172) b9
  have b66 : ¬ v 66 := u5x2 (d16959 v h) (neg2 b256) b15 b302 b303
  have b67 : ¬ v 67 := u5x2 (d17007 v h) (neg2 b256) b15 b330 b331
  have b45 : ¬ v 45 := u4x3 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b43)
  exact u5x5 h.g17.c2142 b41 b45 b66 b67 (neg2 b88)

theorem d19908 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 71 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b34 : v 34 := u8x0 (d19906 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b331 : ¬ v 331 := u2x1 (d16345 v h) (neg2 b189)
  have b76 : ¬ v 76 := u8x0 (d19870 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b6 : v 6 := u8x0 (d19892 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b75 : v 75 := u12x0 (d19895 v h) (neg2 b6) b76 b71 (neg2 b26) b331 b275 b4 b72 b154 b74 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b118 : ¬ v 118 := u7x0 (d19866 v h) b71 (neg2 b26) b4 b72 (neg2 b17) (neg2 b25)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b122 : v 122 := u9x0 (d19907 v h) (neg2 b2) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b31 : ¬ v 31 := u8x0 (d19899 v h) (neg2 b84) (neg2 b2) (neg2 b34) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b70)
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b243 : ¬ v 243 := u3x0 h.g32.c4042 (neg2 b84) b37
  have b207 : ¬ v 207 := u3x0 h.g29.c3810 (neg2 b84) b37
  have b171 : ¬ v 171 := u3x0 h.g27.c3578 (neg2 b84) b37
  have b244 : ¬ v 244 := u5x2 (d17289 v h) b10 (neg2 b70) b243 b242
  have b208 : ¬ v 208 := u5x2 (d17241 v h) b10 (neg2 b70) b207 b206
  have b172 : ¬ v 172 := u5x3 (d17185 v h) b10 (neg2 b70) b171 b170
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d19909 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b331 : ¬ v 331 := u2x1 (d16345 v h) (neg2 b189)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b76 : ¬ v 76 := u8x0 (d19870 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b6 : v 6 := u8x0 (d19892 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b75 : v 75 := u12x0 (d19895 v h) (neg2 b6) b76 b71 (neg2 b26) b331 b275 b4 b72 b154 b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b43 : v 43 := u8x0 (d19902 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b34 : v 34 := u8x0 (d19906 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b2 : ¬ v 2 := u8x0 (d19908 v h) b71 (neg2 b26) b4 b72 b41 b74 b18
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b12 : v 12 := u15x4 (d19881 v h) b2 (neg2 b158) (neg2 b34) (neg2 b43) b190 b27 (neg2 b75) b76 (neg2 b26) b4 b72 b41 b74 b18
  have b42 : ¬ v 42 := u14x4 (d19781 v h) b156 b2 b27 b76 (neg2 b158) b33 (neg2 b34) (neg2 b26) b4 b41 (neg2 b3) b101 b74
  have b5 : ¬ v 5 := u4x0 h.g0.c16 (neg2 b11) (neg2 b6) (neg2 b12)
  exact u10x10 (d18568 v h) b5 b42 (neg2 b34) b2 b4 (neg2 b26) (neg2 b25) b106 b33 b18

theorem d19910 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 71 ∨ ¬ v 26 ∨ v 4 ∨ v 154 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b34 : v 34 := u7x2 (d19814 v h) (neg2 b76) (neg2 b71) b4 b154 b74 b18
  have b118 : v 118 := u8x3 (d19805 v h) (neg2 b76) b120 b156 b4 b154 (neg2 b70) b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b81 : v 81 := u2x1 h.g23.c3226 (neg2 b118)
  exact u2x2 (d7928 v h) (neg2 b81) b33

theorem d19911 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 75 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b71 : v 71 := u7x0 (d19909 v h) (neg2 b26) b4 b72 b41 b74 b18
  have b76 : ¬ v 76 := u7x0 (d19910 v h) (neg2 b71) (neg2 b26) b4 b154 b74 b18
  have b118 : ¬ v 118 := u4x0 (d19831 v h) b76 (neg2 b25) b18
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b73 : v 73 := u4x3 (d17564 v h) b6 (neg2 b71) (neg2 b70)
  have b22 : ¬ v 22 := u14x1 (d19875 v h) b43 b27 (neg2 b75) b6 b76 b118 (neg2 b26) b377 b275 b4 b41 b74 b18
  exact u5x5 h.g12.c1403 b18 (neg2 b73) b22 (neg2 b75) b72

theorem d19912 (v : Nat → Prop) (h : Inputs v) : v 261 ∨ v 43 ∨ v 27 ∨ ¬ v 2 ∨ v 34 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : ¬ v 261 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b71 : v 71 := u7x0 (d19909 v h) (neg2 b26) b4 b72 b41 b74 b18
  have b76 : ¬ v 76 := u7x0 (d19910 v h) (neg2 b71) (neg2 b26) b4 b154 b74 b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b6 : v 6 := u10x0 (d19911 v h) b43 b27 (neg2 b75) (neg2 b26) b4 b72 b41 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b5 : v 5 := u13x0 (d18669 v h) b261 b72 (neg2 b75) (neg2 b158) (neg2 b26) (neg2 b2) b27 (neg2 b25) b74 b76 (neg2 b3) b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b81 : v 81 := u13x9 (d18557 v h) b34 (neg2 b5) (neg2 b2) (neg2 b26) (neg2 b6) b43 b27 (neg2 b25) b74 b76 (neg2 b3) b18
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b83 : ¬ v 83 := u5x3 h.g16.c1954 b35 (neg2 b81) b74 b76
  exact u2x2 h.g23.c3209 (neg2 b115) b83

theorem d19913 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 27 ∨ ¬ v 2 ∨ v 34 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b71 : v 71 := u7x0 (d19909 v h) (neg2 b26) b4 b72 b41 b74 b18
  have b76 : ¬ v 76 := u7x0 (d19910 v h) (neg2 b71) (neg2 b26) b4 b154 b74 b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b118 : ¬ v 118 := u4x0 (d19831 v h) b76 (neg2 b25) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : v 6 := u10x0 (d19911 v h) b43 b27 (neg2 b75) (neg2 b26) b4 b72 b41 b74 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b73 : v 73 := u11x0 (d18528 v h) (neg2 b2) (neg2 b26) (neg2 b6) b43 b27 (neg2 b25) b74 b76 (neg2 b3) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b261 : v 261 := u11x0 (d19912 v h) b43 b27 (neg2 b2) b34 (neg2 b26) b4 b72 b41 b74 b18
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  have b33 : ¬ v 33 := u4x2 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b38)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b5 : ¬ v 5 := u13x1 (d18557 v h) b34 (neg2 b2) (neg2 b26) (neg2 b6) b43 b27 (neg2 b25) b74 b81 b76 (neg2 b3) b18
  have b42 : v 42 := u12x0 (d18550 v h) b34 (neg2 b75) (neg2 b73) (neg2 b26) b19 b43 (neg2 b25) b101 b81 (neg2 b3) b18
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b29 : ¬ v 29 := u8x1 (d18547 v h) (neg2 b42) (neg2 b13) (neg2 b2) (neg2 b26) b43 b74 b76
  exact u5x5 h.g15.c1740 b27 b29 b74 b31 b76

theorem d19914 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 43 ∨ v 27 ∨ ¬ v 75 ∨ ¬ v 2 ∨ v 34 ∨ v 76 ∨ ¬ v 71 ∨ v 4 ∨ v 72 ∨ v 85 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b118 : ¬ v 118 := u4x0 (d19831 v h) b76 (neg2 b25) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b73 : v 73 := u4x3 (d17564 v h) b6 (neg2 b71) (neg2 b70)
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b10 : v 10 := u5x1 h.g11.c1168 b6 b74 (neg2 b71) b76
  have b21 : ¬ v 21 := u8x0 (d18661 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b17) (neg2 b3)
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b77 : ¬ v 77 := u4x2 (d17357 v h) b106 b107 b27
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b79 : ¬ v 79 := u5x3 h.g15.c1737 b27 b29 b74 b76
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  have b246 : ¬ v 246 := u3x0 h.g32.c4056 (neg2 b71) b12
  have b174 : ¬ v 174 := u3x0 h.g27.c3592 (neg2 b71) b12
  have b261 : ¬ v 261 := u10x0 (d18441 v h) b85 b42 b161 b120 b4 b160 (neg2 b70) b118 b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b135 : ¬ v 135 := u2x0 h.g24.c3341 b84
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b46 : v 46 := u10x1 (d19757 v h) (neg2 b73) b12 b122 b193 b229 (neg2 b71) b4 (neg2 b70) b18
  have b136 : ¬ v 136 := u4x1 (d17128 v h) b82 b135 b134
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b80 : ¬ v 80 := u6x0 (d12537 v h) b210 b174 b246 b30 b11
  exact u19x19 (d19140 v h) b4 b6 (neg2 b5) b122 b34 (neg2 b73) b193 b229 (neg2 b158) b80 b79 b154 b281 (neg2 b75) (neg2 b2) (neg2 b3) b77 b101 b18

theorem d19915 (v : Nat → Prop) (h : Inputs v) : v 122 ∨ v 27 ∨ ¬ v 2 ∨ v 34 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : ¬ v 122 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b71 : v 71 := u7x0 (d19909 v h) (neg2 b26) b4 b72 b41 b74 b18
  have b76 : ¬ v 76 := u7x0 (d19910 v h) (neg2 b71) (neg2 b26) b4 b154 b74 b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b43 : v 43 := u10x0 (d19913 v h) b27 (neg2 b2) b34 (neg2 b26) b4 b72 b41 b74 b18
  have b6 : v 6 := u13x0 (d19914 v h) (neg2 b43) b27 (neg2 b75) (neg2 b2) b34 b76 (neg2 b71) b4 b72 b85 b74 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b5 : v 5 := u13x0 (d18669 v h) b261 b72 (neg2 b75) (neg2 b158) (neg2 b26) (neg2 b2) b27 (neg2 b25) b74 b76 (neg2 b3) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b42 : ¬ v 42 := u10x4 (d19778 v h) (neg2 b2) (neg2 b43) b27 b76 (neg2 b158) (neg2 b26) b72 b74 b18
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b230 : ¬ v 230 := u9x0 (d12766 v h) b377 b349 b42 b293 b376 b348 b292 b101
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b73 : v 73 := u17x0 (d19758 v h) b122 (neg2 b43) b27 b193 b76 (neg2 b157) (neg2 b158) b178 b192 (neg2 b71) (neg2 b2) (neg2 b26) (neg2 b3) (neg2 b25) b101 b74
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b23 : ¬ v 23 := u13x4 (d19037 v h) b4 b122 b192 b228 b190 b226 (neg2 b22) b193 b229 (neg2 b17) (neg2 b3) (neg2 b70)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b9 : ¬ v 9 := u7x0 (d18672 v h) b194 b230 (neg2 b5) b122 (neg2 b6) (neg2 b43)
  have b144 : ¬ v 144 := u5x2 (d17149 v h) b23 (neg2 b73) b142 b143
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b252 : v 252 := u5x0 (d17020 v h) b337 b338 b339 (neg2 b75)
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  exact u6x6 (d16923 v h) (neg2 b252) b23 (neg2 b73) b282 b283 b281

theorem d19916 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 2 ∨ v 34 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b71 : v 71 := u7x0 (d19909 v h) (neg2 b26) b4 b72 b41 b74 b18
  have b76 : ¬ v 76 := u7x0 (d19910 v h) (neg2 b71) (neg2 b26) b4 b154 b74 b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b118 : ¬ v 118 := u4x0 (d19831 v h) b76 (neg2 b25) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b43 : v 43 := u10x0 (d19913 v h) b27 (neg2 b2) b34 (neg2 b26) b4 b72 b41 b74 b18
  have b6 : v 6 := u13x0 (d19914 v h) (neg2 b43) b27 (neg2 b75) (neg2 b2) b34 b76 (neg2 b71) b4 b72 b85 b74 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b122 : v 122 := u10x0 (d19915 v h) b27 (neg2 b2) b34 (neg2 b26) b4 b72 b41 b74 b18
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b365 : ¬ v 365 := u3x0 h.g54.c7293 (neg2 b122) b18
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b42 : ¬ v 42 := u15x0 (d19904 v h) (neg2 b163) b365 b309 b337 (neg2 b2) (neg2 b43) b19 b27 b76 (neg2 b26) b275 (neg2 b17) (neg2 b25) b74
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : v 160 := u10x6 (d18441 v h) (neg2 b261) b85 b42 b161 b120 b4 (neg2 b70) b118 b18
  exact u2x2 h.g26.c3499 (neg2 b160) b86

theorem d19917 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 34 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b71 : v 71 := u7x0 (d19909 v h) (neg2 b26) b4 b72 b41 b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b27 : v 27 := u9x0 (d19916 v h) (neg2 b2) b34 (neg2 b26) b4 b72 b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  exact u3x3 (d17352 v h) b5 b106 b107

theorem d19918 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 111 ∨ v 27 ∨ ¬ v 90 ∨ ¬ v 53 ∨ v 76 ∨ ¬ v 71 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b10 : v 10 := u5x1 h.g11.c1168 b6 b74 (neg2 b71) b76
  have b110 : v 110 := u5x3 (d16165 v h) b107 b111 b27 b106
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b52 : v 52 := u3x2 h.g22.c3174 (neg2 b110) (neg2 b90)
  exact u4x4 h.g3.c327 (neg2 b8) (neg2 b10) (neg2 b52) (neg2 b53)

theorem d19919 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 6 ∨ v 111 ∨ ¬ v 75 ∨ v 27 ∨ v 86 ∨ v 42 ∨ v 197 ∨ ¬ v 83 ∨ v 89 ∨ ¬ v 88 ∨ ¬ v 158 ∨ v 34 ∨ v 76 ∨ ¬ v 26 ∨ v 377 ∨ v 376 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b235 : ¬ v 235 := u5x1 (d17093 v h) b43 (neg2 b88) b376 b377
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b199 : v 199 := u5x3 h.g35.c4510 b18 b34 (neg2 b158) b235
  have b196 : v 196 := u5x1 (d17225 v h) b89 (neg2 b199) b198 b197
  have b78 : ¬ v 78 := u3x1 h.g28.c3735 (neg2 b196) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b107 : v 107 := u5x0 (d16165 v h) b111 b27 b110 b106
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b73 : ¬ v 73 := u12x3 (d18550 v h) b42 b34 (neg2 b75) (neg2 b26) b19 b43 (neg2 b25) b101 b81 (neg2 b3) b18
  exact u16x16 (d18594 v h) b73 b125 b345 b266 b86 b82 (neg2 b6) b43 b27 (neg2 b25) (neg2 b70) b74 b81 b76 (neg2 b17) (neg2 b3)

theorem d19920 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 90 ∨ v 86 ∨ v 143 ∨ v 135 ∨ v 126 ∨ ¬ v 45 ∨ v 68 ∨ ¬ v 88 ∨ ¬ v 50 ∨ v 261 ∨ v 66 ∨ v 34 ∨ v 76 ∨ ¬ v 71 ∨ ¬ v 26 ∨ v 377 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b42 : ¬ v 42 := u4x0 h.g8.c710 (neg2 b45) (neg2 b50) (neg2 b53)
  have b29 : ¬ v 29 := u4x1 h.g6.c570 (neg2 b26) (neg2 b50) (neg2 b53)
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b79 : ¬ v 79 := u5x3 h.g15.c1737 b27 b29 b74 b76
  have b75 : v 75 := u5x3 h.g15.c1734 b27 b29 b74 b76
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b55 : ¬ v 55 := u4x3 h.g6.c572 (neg2 b26) (neg2 b31) (neg2 b50)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b6 : v 6 := u9x0 (d19918 v h) b111 b27 (neg2 b90) (neg2 b53) b76 (neg2 b71) (neg2 b70) b74
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b43 : v 43 := u19x0 (d19919 v h) (neg2 b6) b111 (neg2 b75) b27 b86 b42 b197 (neg2 b83) b89 (neg2 b88) (neg2 b158) b34 b76 (neg2 b26) b377 b376 b74 b18
  have b10 : ¬ v 10 := u4x1 h.g3.c295 (neg2 b6) (neg2 b43) (neg2 b45)
  have b51 : ¬ v 51 := u7x2 (d8734 v h) b68 b49 b67 b66 b41 (neg2 b43)
  have b134 : ¬ v 134 := u3x0 h.g24.c3335 (neg2 b71) b10
  have b73 : v 73 := u5x1 h.g19.c2580 b51 b74 b55 b76
  have b136 : ¬ v 136 := u5x2 (d17129 v h) b10 (neg2 b70) b135 b134
  have b144 : ¬ v 144 := u5x2 (d17149 v h) b23 (neg2 b73) b142 b143
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  exact u8x8 (d18674 v h) (neg2 b267) b144 b180 b281 b23 (neg2 b73) b282 b19

theorem d19921 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b71 : v 71 := u7x0 (d19909 v h) (neg2 b26) b4 b72 b41 b74 b18
  have b76 : ¬ v 76 := u7x0 (d19910 v h) (neg2 b71) (neg2 b26) b4 b154 b74 b18
  have b118 : ¬ v 118 := u4x0 (d19831 v h) b76 (neg2 b25) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b2 : ¬ v 2 := u8x0 (d19917 v h) b34 (neg2 b26) b4 b72 b41 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b50 : v 50 := u4x1 (d19498 v h) b34 (neg2 b158) b2
  have b194 : ¬ v 194 := u4x0 (d19501 v h) b34 b2 (neg2 b158)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b188 : ¬ v 188 := u3x0 h.g28.c3687 (neg2 b88) b41
  have b256 : v 256 := u4x0 (d17090 v h) (neg2 b88) b376 b377
  have b45 : v 45 := u5x1 (d17094 v h) (neg2 b244) (neg2 b88) b376 b377
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b135 : ¬ v 135 := u2x0 h.g24.c3341 b84
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b15 : v 15 := u4x3 (d16909 v h) b274 b275 (neg2 b256)
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  have b187 : ¬ v 187 := u2x0 h.g28.c3673 b91
  have b86 : ¬ v 86 := u5x1 (d17220 v h) b41 b188 b187 (neg2 b189)
  have b90 : v 90 := u4x0 (d17216 v h) b188 b187 (neg2 b189)
  have b27 : v 27 := u20x0 (d19920 v h) (neg2 b90) b86 b143 b135 b126 (neg2 b45) b68 (neg2 b88) (neg2 b50) b261 b66 b34 b76 (neg2 b71) (neg2 b26) b377 b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b43 : v 43 := u17x2 (d19885 v h) (neg2 b158) b34 (neg2 b27) b156 b228 b192 b120 b6 b76 b118 (neg2 b26) (neg2 b189) b4 b41 b74 b18
  have b73 : v 73 := u4x3 (d17564 v h) b6 (neg2 b71) (neg2 b70)
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b10 : v 10 := u5x1 h.g11.c1168 b6 b74 (neg2 b71) b76
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b9 : ¬ v 9 := u4x1 h.g1.c127 (neg2 b5) (neg2 b43) (neg2 b45)
  have b48 : ¬ v 48 := u4x3 h.g1.c130 (neg2 b5) (neg2 b15) (neg2 b43)
  have b208 : ¬ v 208 := u5x3 h.g40.c5264 b21 b127 b163 (neg2 b244)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b16 : v 16 := u5x0 h.g44.c6172 b122 b48 b194 b230
  have b283 : ¬ v 283 := u2x0 h.g46.c6611 b208
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  exact u6x6 (d16924 v h) (neg2 b256) b24 (neg2 b73) b282 b283 b281

theorem d19922 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 27 ∨ ¬ v 2 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b71 : v 71 := u7x0 (d19909 v h) (neg2 b26) b4 b72 b41 b74 b18
  have b76 : ¬ v 76 := u7x0 (d19910 v h) (neg2 b71) (neg2 b26) b4 b154 b74 b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b34 : v 34 := u7x0 (d19921 v h) (neg2 b26) b4 b72 b41 b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u4x0 (d19831 v h) b76 (neg2 b25) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b10 : v 10 := u5x1 h.g11.c1168 b6 b74 (neg2 b71) b76
  have b43 : v 43 := u10x1 (d19911 v h) b6 b27 (neg2 b75) (neg2 b26) b4 b72 b41 b74 b18
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b79 : ¬ v 79 := u5x3 h.g15.c1737 b27 b29 b74 b76
  have b261 : ¬ v 261 := u10x0 (d18441 v h) b85 b42 b161 b120 b4 b160 (neg2 b70) b118 b18
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  have b84 : ¬ v 84 := u8x1 (d19899 v h) (neg2 b31) (neg2 b2) (neg2 b34) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b70)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b37 : v 37 := u5x1 h.g16.c1984 b35 b74 b39 b76
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b110 : v 110 := u5x3 (d16165 v h) b107 b111 b27 b106
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b235 : v 235 := u7x2 (d15236 v h) b127 b23 b163 (neg2 b31) b18 (neg2 b26)
  have b36 : ¬ v 36 := u4x2 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b37)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  exact u6x6 (d8901 v h) (neg2 b199) b27 b81 b36 b35 (neg2 b235)

theorem d19923 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 27 ∨ ¬ v 2 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b6 : v 6 := u9x0 (d19922 v h) b27 (neg2 b2) (neg2 b26) b4 b72 b41 b74 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b71 : v 71 := u7x0 (d19909 v h) (neg2 b26) b4 b72 b41 b74 b18
  have b76 : ¬ v 76 := u7x0 (d19910 v h) (neg2 b71) (neg2 b26) b4 b154 b74 b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b34 : v 34 := u7x0 (d19921 v h) (neg2 b26) b4 b72 b41 b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b118 : ¬ v 118 := u4x0 (d19831 v h) b76 (neg2 b25) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b73 : v 73 := u11x0 (d18528 v h) (neg2 b2) (neg2 b26) (neg2 b6) b43 b27 (neg2 b25) b74 b76 (neg2 b3) b18
  have b158 : ¬ v 158 := u13x0 (d19898 v h) (neg2 b2) (neg2 b34) b43 (neg2 b75) (neg2 b6) b76 (neg2 b26) b4 b72 b154 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b281 : ¬ v 281 := u3x0 h.g46.c6597 (neg2 b122) b18
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b31 : ¬ v 31 := u8x0 (d19899 v h) (neg2 b84) (neg2 b2) (neg2 b34) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b70)
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b42 : ¬ v 42 := u8x0 (d19900 v h) (neg2 b29) (neg2 b2) (neg2 b34) b43 b76 (neg2 b26) b74
  have b194 : ¬ v 194 := u9x0 (d18665 v h) b21 (neg2 b73) (neg2 b75) b282 b338 b281 b337 b18
  have b230 : v 230 := u5x4 h.g40.c5233 b10 b37 b158 b194
  exact u9x9 (d12766 v h) (neg2 b230) b377 b349 b42 b293 b376 b348 b292 b101

theorem d19924 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 27 ∨ ¬ v 2 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b43 : v 43 := u9x0 (d19923 v h) b27 (neg2 b2) (neg2 b26) b4 b72 b41 b74 b18
  have b6 : v 6 := u9x0 (d19922 v h) b27 (neg2 b2) (neg2 b26) b4 b72 b41 b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b71 : v 71 := u7x0 (d19909 v h) (neg2 b26) b4 b72 b41 b74 b18
  have b76 : ¬ v 76 := u7x0 (d19910 v h) (neg2 b71) (neg2 b26) b4 b154 b74 b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b34 : v 34 := u7x0 (d19921 v h) (neg2 b26) b4 b72 b41 b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b118 : ¬ v 118 := u4x0 (d19831 v h) b76 (neg2 b25) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b42 : ¬ v 42 := u10x4 (d19778 v h) (neg2 b2) (neg2 b43) b27 b76 (neg2 b158) (neg2 b26) b72 b74 b18
  have b274 : v 274 := u14x1 (d19806 v h) (neg2 b158) b42 (neg2 b2) (neg2 b43) b27 (neg2 b71) (neg2 b34) (neg2 b26) b4 b72 b154 b74 b18
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b230 : ¬ v 230 := u9x0 (d12766 v h) b377 b349 b42 b293 b376 b348 b292 b101
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b5 : v 5 := u13x0 (d18669 v h) b261 b72 (neg2 b75) (neg2 b158) (neg2 b26) (neg2 b2) b27 (neg2 b25) b74 b76 (neg2 b3) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b10 : v 10 := u3x1 (d12729 v h) (neg2 b172) b261
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b73 : v 73 := u17x0 (d19758 v h) b122 (neg2 b43) b27 b193 b76 (neg2 b157) (neg2 b158) b178 b192 (neg2 b71) (neg2 b2) (neg2 b26) (neg2 b3) (neg2 b25) b101 b74
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b22 : v 22 := u5x2 h.g13.c1430 b18 b21 (neg2 b75) b72
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b46 : v 46 := u10x1 (d19757 v h) (neg2 b73) b12 b122 b193 b229 (neg2 b71) b4 (neg2 b70) b18
  have b15 : ¬ v 15 := u8x0 (d19791 v h) (neg2 b6) b194 b230 (neg2 b5) (neg2 b2) (neg2 b43) (neg2 b34)
  have b7 : ¬ v 7 := u8x0 (d19790 v h) (neg2 b6) b194 b230 (neg2 b5) (neg2 b2) (neg2 b43) (neg2 b34)
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  exact u4x4 (d7924 v h) b11 b13 b7 b15

theorem d19925 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 2 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b71 : v 71 := u7x0 (d19909 v h) (neg2 b26) b4 b72 b41 b74 b18
  have b76 : ¬ v 76 := u7x0 (d19910 v h) (neg2 b71) (neg2 b26) b4 b154 b74 b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b118 : ¬ v 118 := u4x0 (d19831 v h) b76 (neg2 b25) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : v 6 := u9x0 (d19922 v h) b27 (neg2 b2) (neg2 b26) b4 b72 b41 b74 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b43 : v 43 := u9x0 (d19923 v h) b27 (neg2 b2) (neg2 b26) b4 b72 b41 b74 b18
  have b158 : ¬ v 158 := u9x0 (d19924 v h) b27 (neg2 b2) (neg2 b26) b4 b72 b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b365 : ¬ v 365 := u3x0 h.g54.c7293 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b42 : ¬ v 42 := u15x0 (d19904 v h) (neg2 b163) b365 b309 b337 (neg2 b2) (neg2 b43) b19 b27 b76 (neg2 b26) b275 (neg2 b17) (neg2 b25) b74
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : v 160 := u10x6 (d18441 v h) (neg2 b261) b85 b42 b161 b120 b4 (neg2 b70) b118 b18
  exact u2x2 h.g26.c3499 (neg2 b160) b86

theorem d19926 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b71 : v 71 := u7x0 (d19909 v h) (neg2 b26) b4 b72 b41 b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b27 : v 27 := u8x0 (d19925 v h) (neg2 b2) (neg2 b26) b4 b72 b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  exact u3x3 (d17352 v h) b5 b106 b107

theorem d19927 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 27 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u7x0 (d19926 v h) (neg2 b26) b4 b72 b41 b74 b18
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b71 : v 71 := u7x0 (d19909 v h) (neg2 b26) b4 b72 b41 b74 b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b34 : v 34 := u7x0 (d19921 v h) (neg2 b26) b4 b72 b41 b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b76 : ¬ v 76 := u7x0 (d19910 v h) (neg2 b71) (neg2 b26) b4 b154 b74 b18
  have b42 : ¬ v 42 := u14x4 (d19781 v h) b156 b2 b27 b76 (neg2 b158) b33 (neg2 b34) (neg2 b26) b4 b41 (neg2 b3) b101 b74
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b73 : v 73 := u4x3 (d17564 v h) b6 (neg2 b71) (neg2 b70)
  have b43 : v 43 := u5x2 h.g36.c4709 b6 b122 b194 b230
  have b75 : v 75 := u7x0 (d18643 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b12 : v 12 := u15x4 (d19881 v h) b2 (neg2 b158) (neg2 b34) (neg2 b43) b190 b27 (neg2 b75) b76 (neg2 b26) b4 b72 b41 b74 b18
  exact u4x4 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17) (neg2 b22)

theorem d19928 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u7x0 (d19926 v h) (neg2 b26) b4 b72 b41 b74 b18
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b71 : v 71 := u7x0 (d19909 v h) (neg2 b26) b4 b72 b41 b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b256 : v 256 := u4x0 (d17090 v h) (neg2 b88) b376 b377
  have b15 : v 15 := u4x3 (d16909 v h) b274 b275 (neg2 b256)
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b34 : v 34 := u7x0 (d19921 v h) (neg2 b26) b4 b72 b41 b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b76 : ¬ v 76 := u7x0 (d19910 v h) (neg2 b71) (neg2 b26) b4 b154 b74 b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b42 : ¬ v 42 := u14x4 (d19781 v h) b156 b2 b27 b76 (neg2 b158) b33 (neg2 b34) (neg2 b26) b4 b41 (neg2 b3) b101 b74
  have b5 : v 5 := u10x0 (d18568 v h) b42 (neg2 b34) b2 b4 (neg2 b26) (neg2 b25) b106 b33 b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b6 : v 6 := u8x0 (d19927 v h) b27 (neg2 b26) b4 b72 b41 b74 b18
  have b43 : v 43 := u13x5 (d18581 v h) b42 (neg2 b34) b2 (neg2 b26) (neg2 b6) b27 (neg2 b25) b74 b33 b76 (neg2 b3) b18
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b48 : ¬ v 48 := u4x3 h.g1.c130 (neg2 b5) (neg2 b15) (neg2 b43)
  exact u5x5 h.g44.c6172 b16 b122 b48 b194 b230

theorem d19929 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b71 : v 71 := u7x0 (d19909 v h) (neg2 b26) b4 b72 b41 b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b76 : ¬ v 76 := u7x0 (d19910 v h) (neg2 b71) (neg2 b26) b4 b154 b74 b18
  have b118 : ¬ v 118 := u4x0 (d19831 v h) b76 (neg2 b25) b18
  have b34 : v 34 := u7x0 (d19921 v h) (neg2 b26) b4 b72 b41 b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b2 : ¬ v 2 := u7x0 (d19926 v h) (neg2 b26) b4 b72 b41 b74 b18
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b45 : v 45 := u5x1 (d17094 v h) (neg2 b244) (neg2 b88) b376 b377
  have b27 : v 27 := u7x0 (d19928 v h) (neg2 b26) b4 b72 b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b75 : v 75 := u11x2 (d18432 v h) (neg2 b88) (neg2 b34) (neg2 b26) (neg2 b27) (neg2 b25) b74 b81 b76 (neg2 b3) b18
  have b43 : v 43 := u12x0 (d19888 v h) (neg2 b27) (neg2 b75) b6 b76 b118 (neg2 b26) (neg2 b189) b4 b41 b74 b18
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b73 : v 73 := u4x3 (d17564 v h) b6 (neg2 b71) (neg2 b70)
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b10 : v 10 := u5x1 h.g11.c1168 b6 b74 (neg2 b71) b76
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b67 : ¬ v 67 := u11x0 (d18428 v h) b12 b229 b193 (neg2 b43) b2 b190 b226 (neg2 b5) b4 (neg2 b70)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b46 : v 46 := u10x1 (d19757 v h) (neg2 b73) b12 b122 b193 b229 (neg2 b71) b4 (neg2 b70) b18
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b38 : ¬ v 38 := u4x1 h.g7.c639 (neg2 b37) (neg2 b45) (neg2 b46)
  have b267 : ¬ v 267 := u7x0 (d18429 v h) b11 b176 b274 b21 b6 (neg2 b70)
  have b127 : ¬ v 127 := u9x1 (d18431 v h) (neg2 b71) b38 b11 b12 (neg2 b73) b124 b19 b6
  exact u3x3 (d17361 v h) b127 b266 b267

theorem d19931 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 76 ∨ v 26 ∨ v 4 ∨ v 154 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b118 : ¬ v 118 := u5x0 (d19837 v h) (neg2 b71) b26 b74 b18
  exact u8x8 (d19805 v h) (neg2 b76) b120 b156 b118 b4 b154 (neg2 b70) b18

theorem d19932 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 26 ∨ v 4 ∨ v 72 ∨ v 154 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b71 : ¬ v 71 := u7x0 (d19931 v h) (neg2 b76) b26 b4 b154 b74 b18
  have b69 : v 69 := u7x4 (d12372 v h) b72 b18 b71 b26 (neg2 b17) (neg2 b25)
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b120 : ¬ v 120 := u5x0 (d19812 v h) (neg2 b69) b26 b74 b18
  have b156 : ¬ v 156 := u5x0 (d19818 v h) (neg2 b69) b26 b74 b18
  exact u8x8 (d19805 v h) (neg2 b76) b120 b156 b118 b4 b154 (neg2 b70) b18

theorem d19933 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 27 ∨ v 26 ∨ v 4 ∨ v 72 ∨ v 154 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b76 : ¬ v 76 := u7x0 (d19932 v h) b26 b4 b72 b154 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b122 : ¬ v 122 := u8x1 (d19829 v h) b6 b27 b76 b26 b4 b74 b18
  have b75 : v 75 := u7x0 (d18643 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b71 : ¬ v 71 := u11x4 (d19825 v h) b6 b80 b27 b76 b78 (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70) b74
  have b69 : ¬ v 69 := u11x4 (d19819 v h) b6 b27 b80 b76 b78 (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70) b74
  exact u7x7 (d12372 v h) b72 b18 b71 b26 b69 (neg2 b17) (neg2 b25)

theorem d19934 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 34 ∨ v 43 ∨ v 71 ∨ v 27 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b26 : ¬ v 26 := u6x0 (d19929 v h) b4 b72 b41 b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b69 : v 69 := u7x4 (d12372 v h) b72 b18 b71 b26 (neg2 b17) (neg2 b25)
  have b156 : ¬ v 156 := u5x0 (d19818 v h) (neg2 b69) b26 b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b6 : v 6 := u8x0 (d19933 v h) b27 b26 b4 b72 b154 b74 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b76 : ¬ v 76 := u7x0 (d19932 v h) b26 b4 b72 b154 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b188 : ¬ v 188 := u3x0 h.g28.c3687 (neg2 b88) b41
  have b77 : v 77 := u8x5 (d18718 v h) b80 b78 (neg2 b6) b27 b43 (neg2 b70) b106
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b30 : v 30 := u5x2 h.g14.c1644 b26 (neg2 b77) b71 b72
  have b79 : ¬ v 79 := u5x3 h.g15.c1710 b27 (neg2 b77) b74 b76
  have b75 : v 75 := u5x3 h.g15.c1707 b27 (neg2 b77) b74 b76
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b33 : ¬ v 33 := u6x4 (d15596 v h) b79 b78 (neg2 b17) b80 (neg2 b3)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b73 : ¬ v 73 := u5x1 h.g12.c1400 b18 b22 b71 b72
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b86 : ¬ v 86 := u5x1 (d17220 v h) b41 b188 b187 (neg2 b189)
  exact u16x16 (d18594 v h) b73 b125 b345 b266 b86 b82 (neg2 b6) b43 b27 (neg2 b25) (neg2 b70) b74 b81 b76 (neg2 b17) (neg2 b3)

theorem d19935 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 43 ∨ v 71 ∨ v 27 ∨ ¬ v 2 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b26 : ¬ v 26 := u6x0 (d19929 v h) b4 b72 b41 b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b69 : v 69 := u7x4 (d12372 v h) b72 b18 b71 b26 (neg2 b17) (neg2 b25)
  have b120 : ¬ v 120 := u5x0 (d19812 v h) (neg2 b69) b26 b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b6 : v 6 := u8x0 (d19933 v h) b27 b26 b4 b72 b154 b74 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b76 : ¬ v 76 := u7x0 (d19932 v h) b26 b4 b72 b154 b74 b18
  have b118 : ¬ v 118 := u4x0 (d19831 v h) b76 (neg2 b25) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b158 : ¬ v 158 := u10x0 (d19934 v h) b34 b43 b71 b27 b4 b72 b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b42 : v 42 := u13x2 (d18588 v h) b4 (neg2 b261) b26 (neg2 b6) b43 b27 (neg2 b25) b74 b118 b76 (neg2 b3) b18
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b365 : ¬ v 365 := u3x0 h.g54.c7293 (neg2 b122) b18
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b80 : ¬ v 80 := u3x1 h.g23.c3254 (neg2 b121) b26
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b77 : v 77 := u8x5 (d18718 v h) b80 b78 (neg2 b6) b27 b43 (neg2 b70) b106
  have b79 : ¬ v 79 := u11x1 (d19816 v h) b27 b80 b158 b118 b76 b43 (neg2 b2) b26 b74 b18
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b75 : v 75 := u5x3 h.g15.c1707 b27 (neg2 b77) b74 b76
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b8 : v 8 := u5x0 h.g11.c1228 (neg2 b69) (neg2 b70) b79 b80
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b5 : ¬ v 5 := u14x3 (d18599 v h) b158 (neg2 b75) b4 b34 b26 (neg2 b6) b27 (neg2 b25) b74 b118 b76 (neg2 b3) b18
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b235 : ¬ v 235 := u9x6 (d9406 v h) b19 (neg2 b204) b365 b337 b309 b20 (neg2 b163) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  exact u5x5 h.g39.c5037 b20 b127 b44 (neg2 b204) b235

theorem d19936 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 43 ∨ v 71 ∨ v 27 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b26 : ¬ v 26 := u6x0 (d19929 v h) b4 b72 b41 b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b69 : v 69 := u7x4 (d12372 v h) b72 b18 b71 b26 (neg2 b17) (neg2 b25)
  have b156 : ¬ v 156 := u5x0 (d19818 v h) (neg2 b69) b26 b74 b18
  have b10 : ¬ v 10 := u8x0 (d15760 v h) b71 b18 b72 b26 (neg2 b3) (neg2 b25) (neg2 b17)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b6 : v 6 := u8x0 (d19933 v h) b27 b26 b4 b72 b154 b74 b18
  have b76 : ¬ v 76 := u7x0 (d19932 v h) b26 b4 b72 b154 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b256 : v 256 := u4x0 (d17090 v h) (neg2 b88) b376 b377
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b77 : v 77 := u8x5 (d18718 v h) b80 b78 (neg2 b6) b27 b43 (neg2 b70) b106
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b30 : v 30 := u5x2 h.g14.c1644 b26 (neg2 b77) b71 b72
  have b79 : ¬ v 79 := u5x3 h.g15.c1710 b27 (neg2 b77) b74 b76
  have b31 : v 31 := u5x3 h.g15.c1713 b27 (neg2 b77) b74 b76
  have b15 : v 15 := u4x3 (d16909 v h) b274 b275 (neg2 b256)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b8 : v 8 := u5x0 h.g11.c1228 (neg2 b69) (neg2 b70) b79 b80
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b73 : ¬ v 73 := u5x1 h.g12.c1400 b18 b22 b71 b72
  have b176 : ¬ v 176 := u4x0 (d15219 v h) b22 b12 b18
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b57 : ¬ v 57 := u7x0 (d11907 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b7) (neg2 b15) (neg2 b8)
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b383 : v 383 := u5x1 (d7784 v h) b57 b355 (neg2 b189) b327
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  exact u2x2 h.g56.c7440 (neg2 b383) b184

theorem d19937 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 71 ∨ v 27 ∨ ¬ v 2 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b26 : ¬ v 26 := u6x0 (d19929 v h) b4 b72 b41 b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b69 : v 69 := u7x4 (d12372 v h) b72 b18 b71 b26 (neg2 b17) (neg2 b25)
  have b120 : ¬ v 120 := u5x0 (d19812 v h) (neg2 b69) b26 b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b6 : v 6 := u8x0 (d19933 v h) b27 b26 b4 b72 b154 b74 b18
  have b76 : ¬ v 76 := u7x0 (d19932 v h) b26 b4 b72 b154 b74 b18
  have b118 : ¬ v 118 := u4x0 (d19831 v h) b76 (neg2 b25) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b34 : v 34 := u10x0 (d19935 v h) b43 b71 b27 (neg2 b2) b4 b72 b41 b74 b18
  have b158 : ¬ v 158 := u9x0 (d19936 v h) b43 b71 b27 b4 b72 b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b42 : v 42 := u13x2 (d18588 v h) b4 (neg2 b261) b26 (neg2 b6) b43 b27 (neg2 b25) b74 b118 b76 (neg2 b3) b18
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b285 : ¬ v 285 := u3x0 h.g47.c6630 (neg2 b122) b26
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b80 : ¬ v 80 := u3x1 h.g23.c3254 (neg2 b121) b26
  have b286 : ¬ v 286 := u3x0 h.g47.c6639 (neg2 b163) b27
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b77 : v 77 := u8x5 (d18718 v h) b80 b78 (neg2 b6) b27 b43 (neg2 b70) b106
  have b79 : ¬ v 79 := u11x1 (d19816 v h) b27 b80 b158 b118 b76 b43 (neg2 b2) b26 b74 b18
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b75 : v 75 := u5x3 h.g15.c1707 b27 (neg2 b77) b74 b76
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b8 : v 8 := u5x0 h.g11.c1228 (neg2 b69) (neg2 b70) b79 b80
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b35 : v 35 := u15x2 (d18607 v h) (neg2 b261) (neg2 b75) b4 (neg2 b34) b26 (neg2 b6) b43 b27 (neg2 b25) b74 b118 b76 (neg2 b3) b18
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b287 : ¬ v 287 := u3x0 h.g47.c6648 (neg2 b204) b28
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b235 : ¬ v 235 := u6x1 (d16931 v h) b27 (neg2 b77) b286 b285 b287
  exact u5x5 h.g39.c5091 b20 b36 b44 (neg2 b204) b235

theorem d19938 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 71 ∨ v 27 ∨ ¬ v 2 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b43 : v 43 := u9x0 (d19937 v h) b71 b27 (neg2 b2) b4 b72 b41 b74 b18
  have b26 : ¬ v 26 := u6x0 (d19929 v h) b4 b72 b41 b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b69 : v 69 := u7x4 (d12372 v h) b72 b18 b71 b26 (neg2 b17) (neg2 b25)
  have b156 : ¬ v 156 := u5x0 (d19818 v h) (neg2 b69) b26 b74 b18
  have b10 : ¬ v 10 := u8x0 (d15760 v h) b71 b18 b72 b26 (neg2 b3) (neg2 b25) (neg2 b17)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b6 : v 6 := u8x0 (d19933 v h) b27 b26 b4 b72 b154 b74 b18
  have b76 : ¬ v 76 := u7x0 (d19932 v h) b26 b4 b72 b154 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b82 : v 82 := u15x6 (d19823 v h) (neg2 b157) b27 b76 b10 (neg2 b69) (neg2 b43) b78 b26 b41 (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70) b74
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b256 : v 256 := u4x0 (d17090 v h) (neg2 b88) b376 b377
  have b77 : v 77 := u8x0 (d19820 v h) (neg2 b6) b27 b80 (neg2 b69) (neg2 b43) b78 b106
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b30 : v 30 := u5x2 h.g14.c1644 b26 (neg2 b77) b71 b72
  have b79 : ¬ v 79 := u5x3 h.g15.c1710 b27 (neg2 b77) b74 b76
  have b15 : v 15 := u4x3 (d16909 v h) b274 b275 (neg2 b256)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b33 : ¬ v 33 := u6x4 (d15596 v h) b79 b78 (neg2 b17) b80 (neg2 b3)
  have b40 : ¬ v 40 := u4x3 h.g1.c97 (neg2 b2) (neg2 b15) (neg2 b34)
  have b176 : ¬ v 176 := u4x0 (d15219 v h) b22 b12 b18
  have b318 : ¬ v 318 := u3x0 h.g49.c6902 (neg2 b189) b33
  have b317 : v 317 := u5x2 (d16988 v h) (neg2 b256) b40 b318 (neg2 b82)
  exact u2x2 h.g49.c6893 (neg2 b317) b176

theorem d19939 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 27 ∨ ¬ v 2 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b26 : ¬ v 26 := u6x0 (d19929 v h) b4 b72 b41 b74 b18
  have b6 : v 6 := u8x0 (d19933 v h) b27 b26 b4 b72 b154 b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b76 : ¬ v 76 := u7x0 (d19932 v h) b26 b4 b72 b154 b74 b18
  have b118 : ¬ v 118 := u4x0 (d19831 v h) b76 (neg2 b25) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b69 : v 69 := u7x4 (d12372 v h) b72 b18 b71 b26 (neg2 b17) (neg2 b25)
  have b10 : ¬ v 10 := u8x0 (d15760 v h) b71 b18 b72 b26 (neg2 b3) (neg2 b25) (neg2 b17)
  have b120 : ¬ v 120 := u5x0 (d19812 v h) (neg2 b69) b26 b74 b18
  have b43 : v 43 := u9x0 (d19937 v h) b71 b27 (neg2 b2) b4 b72 b41 b74 b18
  have b158 : ¬ v 158 := u9x0 (d19938 v h) b71 b27 (neg2 b2) b4 b72 b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b80 : ¬ v 80 := u3x1 h.g23.c3254 (neg2 b121) b26
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b77 : v 77 := u8x0 (d19820 v h) (neg2 b6) b27 b80 (neg2 b69) (neg2 b43) b78 b106
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b79 : ¬ v 79 := u5x3 h.g15.c1710 b27 (neg2 b77) b74 b76
  have b31 : v 31 := u5x3 h.g15.c1713 b27 (neg2 b77) b74 b76
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b8 : v 8 := u5x0 h.g11.c1228 (neg2 b69) (neg2 b70) b79 b80
  have b33 : ¬ v 33 := u6x4 (d15596 v h) b79 b78 (neg2 b17) b80 (neg2 b3)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b43)
  have b35 : ¬ v 35 := u7x5 (d18178 v h) (neg2 b43) (neg2 b8) b79 b80 b78 (neg2 b6)
  have b5 : ¬ v 5 := u8x1 (d12194 v h) b80 b10 b14 b79 b78 (neg2 b70) (neg2 b6)
  have b235 : ¬ v 235 := u5x4 (d10513 v h) b35 b33 (neg2 b163) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  exact u5x5 h.g39.c5037 b20 b127 b44 (neg2 b204) b235

theorem d19940 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 197 ∨ v 235 ∨ v 80 ∨ ¬ v 157 ∨ ¬ v 158 ∨ v 43 ∨ ¬ v 71 ∨ ¬ v 6 ∨ v 27 ∨ ¬ v 2 ∨ v 76 ∨ v 78 ∨ v 72 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : v 77 := u8x5 (d18718 v h) b80 b78 (neg2 b6) b27 b43 (neg2 b70) b106
  have b31 : v 31 := u5x3 h.g15.c1713 b27 (neg2 b77) b74 b76
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b345 : ¬ v 345 := u2x0 h.g52.c7125 b180
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b79 : ¬ v 79 := u5x3 h.g15.c1710 b27 (neg2 b77) b74 b76
  have b33 : ¬ v 33 := u6x4 (d15596 v h) b79 b78 (neg2 b17) b80 (neg2 b3)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b75 : v 75 := u5x3 h.g15.c1707 b27 (neg2 b77) b74 b76
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b107 : v 107 := u4x1 (d17357 v h) b106 (neg2 b77) b27
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b199 : v 199 := u5x3 h.g35.c4510 b18 b34 (neg2 b158) b235
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b196 : v 196 := u6x2 (d17228 v h) (neg2 b77) b27 (neg2 b199) b198 b197
  have b127 : ¬ v 127 := u6x2 (d17116 v h) (neg2 b77) b27 b124 b125 b126
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b73 : ¬ v 73 := u12x0 (d19827 v h) (neg2 b75) (neg2 b83) b80 b27 b76 (neg2 b71) (neg2 b2) b78 b72 b74 b18
  have b86 : ¬ v 86 := u3x1 h.g28.c3737 (neg2 b196) b43
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  exact u16x16 (d18590 v h) b73 b87 (neg2 b267) (neg2 b35) b345 b86 b82 (neg2 b6) b43 b27 (neg2 b25) (neg2 b70) b74 b76 (neg2 b17) (neg2 b3)

theorem d19941 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 34 ∨ v 79 ∨ v 80 ∨ ¬ v 2 ∨ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b37 : v 37 := u5x1 h.g17.c2059 b36 b78 b79 b80
  have b45 : ¬ v 45 := u4x3 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b42)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  exact u5x5 h.g18.c2384 b44 b45 b78 b79 b80

theorem d19942 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 43 ∨ v 27 ∨ ¬ v 2 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b71 : v 71 := u8x0 (d19939 v h) b27 (neg2 b2) b4 b72 b41 b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b26 : ¬ v 26 := u6x0 (d19929 v h) b4 b72 b41 b74 b18
  have b6 : v 6 := u8x0 (d19933 v h) b27 b26 b4 b72 b154 b74 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b76 : ¬ v 76 := u7x0 (d19932 v h) b26 b4 b72 b154 b74 b18
  have b118 : ¬ v 118 := u4x0 (d19831 v h) b76 (neg2 b25) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b235 : ¬ v 235 := u5x1 (d17093 v h) b43 (neg2 b88) b376 b377
  have b77 : v 77 := u8x5 (d18718 v h) b80 b78 (neg2 b6) b27 b43 (neg2 b70) b106
  have b79 : ¬ v 79 := u5x3 h.g15.c1710 b27 (neg2 b77) b74 b76
  have b107 : v 107 := u4x1 (d17357 v h) b106 (neg2 b77) b27
  have b75 : v 75 := u5x3 h.g15.c1707 b27 (neg2 b77) b74 b76
  have b197 : ¬ v 197 := u5x0 (d16878 v h) (neg2 b107) b116 (neg2 b17) (neg2 b6)
  have b34 : v 34 := u16x0 (d19940 v h) b197 b235 b80 (neg2 b157) (neg2 b158) b43 (neg2 b71) (neg2 b6) b27 (neg2 b2) b76 b78 b72 b74 b18
  have b42 : ¬ v 42 := u6x0 (d19941 v h) (neg2 b34) b79 b80 (neg2 b2) b78
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b5 : ¬ v 5 := u14x1 (d18609 v h) b42 (neg2 b34) (neg2 b2) b26 (neg2 b6) b43 b27 (neg2 b25) b74 b118 b76 (neg2 b3) b18
  have b199 : v 199 := u9x3 (d15731 v h) b5 b86 b42 b43 b106 b18 b19 b85
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b35 : v 35 := u4x0 (d19531 v h) b5 (neg2 b199) b43
  have b73 : ¬ v 73 := u15x0 (d18604 v h) (neg2 b158) b79 (neg2 b75) b4 (neg2 b35) (neg2 b2) b26 (neg2 b6) b27 b74 b118 b76 (neg2 b3) b18
  exact u14x14 (d18603 v h) b73 b42 (neg2 b199) (neg2 b35) (neg2 b13) b127 (neg2 b34) (neg2 b2) b43 b27 (neg2 b25) b74 b76 b18

theorem d19943 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 27 ∨ ¬ v 2 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b71 : v 71 := u8x0 (d19939 v h) b27 (neg2 b2) b4 b72 b41 b74 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b26 : ¬ v 26 := u6x0 (d19929 v h) b4 b72 b41 b74 b18
  have b6 : v 6 := u8x0 (d19933 v h) b27 b26 b4 b72 b154 b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b76 : ¬ v 76 := u7x0 (d19932 v h) b26 b4 b72 b154 b74 b18
  have b118 : ¬ v 118 := u4x0 (d19831 v h) b76 (neg2 b25) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b158 : ¬ v 158 := u9x0 (d19942 v h) b43 b27 (neg2 b2) b4 b72 b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b42 : v 42 := u13x2 (d18588 v h) b4 (neg2 b261) b26 (neg2 b6) b43 b27 (neg2 b25) b74 b118 b76 (neg2 b3) b18
  have b285 : ¬ v 285 := u3x0 h.g47.c6630 (neg2 b122) b26
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b80 : ¬ v 80 := u3x1 h.g23.c3254 (neg2 b121) b26
  have b77 : v 77 := u8x5 (d18718 v h) b80 b78 (neg2 b6) b27 b43 (neg2 b70) b106
  have b79 : ¬ v 79 := u11x1 (d19816 v h) b27 b80 b158 b118 b76 b43 (neg2 b2) b26 b74 b18
  have b75 : v 75 := u5x3 h.g15.c1707 b27 (neg2 b77) b74 b76
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b34 : ¬ v 34 := u6x1 (d19941 v h) (neg2 b42) b79 b80 (neg2 b2) b78
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b5 : ¬ v 5 := u14x3 (d18599 v h) b158 (neg2 b75) b4 b34 b26 (neg2 b6) b27 (neg2 b25) b74 b118 b76 (neg2 b3) b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  have b73 : ¬ v 73 := u16x3 (d18596 v h) (neg2 b261) b285 b111 (neg2 b75) b47 (neg2 b13) b127 b82 b78 b26 b27 (neg2 b25) b118 (neg2 b17) b18
  exact u5x5 h.g18.c2255 b43 b73 b74 b47 b76

theorem d19944 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ v 27 ∨ ¬ v 2 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b43 : v 43 := u8x0 (d19943 v h) b27 (neg2 b2) b4 b72 b41 b74 b18
  have b71 : v 71 := u8x0 (d19939 v h) b27 (neg2 b2) b4 b72 b41 b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b26 : ¬ v 26 := u6x0 (d19929 v h) b4 b72 b41 b74 b18
  have b76 : ¬ v 76 := u7x0 (d19932 v h) b26 b4 b72 b154 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b82 : v 82 := u12x6 (d19828 v h) (neg2 b157) b27 b76 (neg2 b71) (neg2 b43) (neg2 b2) b26 b72 b41 b74 b18
  have b34 : ¬ v 34 := u13x7 (d19840 v h) (neg2 b2) (neg2 b43) b80 (neg2 b88) b27 b76 (neg2 b71) b78 b72 b41 b74 b18
  exact u3x3 (d12727 v h) b34 b101 (neg2 b82)

theorem d19945 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 199 ∨ v 112 ∨ ¬ v 163 ∨ ¬ v 122 ∨ v 27 ∨ ¬ v 2 ∨ v 76 ∨ v 110 ∨ v 275 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b235 : ¬ v 235 := u4x3 (d16911 v h) b274 b275 b5
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b42 : v 42 := u5x2 h.g35.c4492 b18 (neg2 b122) b199 b235
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  have b31 : v 31 := u5x3 h.g15.c1713 b27 (neg2 b77) b74 b76
  have b23 : v 23 := u5x0 h.g43.c5928 b127 b47 b199 b235
  exact u4x4 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25) (neg2 b31)

theorem d19946 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 2 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b26 : ¬ v 26 := u6x0 (d19929 v h) b4 b72 b41 b74 b18
  have b76 : ¬ v 76 := u7x0 (d19932 v h) b26 b4 b72 b154 b74 b18
  have b118 : ¬ v 118 := u4x0 (d19831 v h) b76 (neg2 b25) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : v 6 := u8x0 (d19933 v h) b27 b26 b4 b72 b154 b74 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b71 : v 71 := u8x0 (d19939 v h) b27 (neg2 b2) b4 b72 b41 b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b43 : v 43 := u8x0 (d19943 v h) b27 (neg2 b2) b4 b72 b41 b74 b18
  have b157 : ¬ v 157 := u8x0 (d19944 v h) b27 (neg2 b2) b4 b72 b41 b74 b18
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b80 : ¬ v 80 := u3x1 h.g23.c3254 (neg2 b121) b26
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b75 : v 75 := u10x0 (d19826 v h) (neg2 b6) b80 b27 b76 (neg2 b71) (neg2 b43) b78 (neg2 b70) b74
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b5 : v 5 := u12x0 (d19945 v h) b199 b112 (neg2 b163) (neg2 b122) b27 (neg2 b2) b76 b110 b275 b74 b18
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : v 160 := u10x6 (d18441 v h) (neg2 b261) b85 b42 b161 b120 b4 (neg2 b70) b118 b18
  exact u2x2 h.g26.c3499 (neg2 b160) b86

theorem d19948 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ ¬ v 27 ∨ ¬ v 2 ∨ v 76 ∨ v 26 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b81 : v 81 := u10x6 (d18460 v h) (neg2 b2) b73 b26 (neg2 b27) (neg2 b25) b74 b76 (neg2 b3) b18
  exact u2x2 (d7928 v h) (neg2 b81) b33

theorem d19949 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b26 : ¬ v 26 := u6x0 (d19929 v h) b4 b72 b41 b74 b18
  have b76 : ¬ v 76 := u7x0 (d19932 v h) b26 b4 b72 b154 b74 b18
  have b118 : ¬ v 118 := u4x0 (d19831 v h) b76 (neg2 b25) b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b27 : v 27 := u7x0 (d19946 v h) (neg2 b2) b4 b72 b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b43 : ¬ v 43 := u11x5 (d19822 v h) (neg2 b27) b118 b4 (neg2 b2) b26 (neg2 b25) b74 b18 b76 (neg2 b3)
  have b73 : v 73 := u7x0 (d19948 v h) (neg2 b27) (neg2 b2) b76 b26 b74 b18
  have b81 : v 81 := u12x8 (d18477 v h) b4 b43 (neg2 b2) (neg2 b73) b26 (neg2 b27) (neg2 b25) b74 b76 (neg2 b3) b18
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b75 : v 75 := u5x3 h.g16.c1951 b35 (neg2 b81) b74 b76
  have b107 : v 107 := u4x1 (d17359 v h) b106 (neg2 b81) b35
  have b39 : v 39 := u5x3 h.g16.c1957 b35 (neg2 b81) b74 b76
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b10 : ¬ v 10 := u8x0 (d15760 v h) b71 b18 b72 b26 (neg2 b3) (neg2 b25) (neg2 b17)
  exact u5x5 h.g11.c1189 b6 b10 b12 b14 b76

theorem d19950 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 345 ∨ v 346 ∨ v 81 ∨ ¬ v 107 ∨ ¬ v 45 ∨ v 235 ∨ ¬ v 256 ∨ ¬ v 157 ∨ ¬ v 6 ∨ ¬ v 244 ∨ v 230 ∨ v 122 ∨ v 101 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inl z))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b194 : ¬ v 194 := u5x3 h.g35.c4513 b18 b34 (neg2 b158) b235
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b40 : v 40 := u5x1 (d17037 v h) (neg2 b256) (neg2 b83) b346 b345
  have b37 : v 37 := u5x1 (d17036 v h) (neg2 b244) (neg2 b83) b346 b345
  have b48 : ¬ v 48 := u4x3 h.g7.c641 (neg2 b37) (neg2 b40) (neg2 b45)
  have b16 : ¬ v 16 := u4x1 h.g3.c270 (neg2 b6) (neg2 b35) (neg2 b40)
  exact u5x5 h.g44.c6172 b16 b122 b48 b194 b230

theorem d19951 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 27 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b26 : ¬ v 26 := u6x0 (d19929 v h) b4 b72 b41 b74 b18
  have b6 : v 6 := u8x0 (d19933 v h) b27 b26 b4 b72 b154 b74 b18
  have b2 : ¬ v 2 := u6x0 (d19949 v h) b4 b72 b41 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b76 : ¬ v 76 := u7x0 (d19932 v h) b26 b4 b72 b154 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b71 : v 71 := u9x2 (d19936 v h) (neg2 b158) b43 b27 b4 b72 b41 b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b256 : v 256 := u4x0 (d17090 v h) (neg2 b88) b376 b377
  have b235 : ¬ v 235 := u5x1 (d17093 v h) b43 (neg2 b88) b376 b377
  have b45 : v 45 := u5x1 (d17094 v h) (neg2 b244) (neg2 b88) b376 b377
  have b77 : v 77 := u8x5 (d18718 v h) b80 b78 (neg2 b6) b27 b43 (neg2 b70) b106
  have b79 : ¬ v 79 := u5x3 h.g15.c1710 b27 (neg2 b77) b74 b76
  have b107 : v 107 := u4x1 (d17357 v h) b106 (neg2 b77) b27
  have b31 : v 31 := u5x3 h.g15.c1713 b27 (neg2 b77) b74 b76
  have b33 : ¬ v 33 := u6x4 (d15596 v h) b79 b78 (neg2 b17) b80 (neg2 b3)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b346 : ¬ v 346 := u3x0 h.g52.c7134 (neg2 b189) b33
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b345 : ¬ v 345 := u2x0 h.g52.c7125 b180
  have b34 : v 34 := u15x0 (d19950 v h) b345 b346 b81 (neg2 b107) (neg2 b45) b235 (neg2 b256) (neg2 b157) (neg2 b6) (neg2 b244) b230 b122 b101 b18
  have b5 : ¬ v 5 := u14x1 (d18616 v h) b4 (neg2 b34) b2 b26 (neg2 b6) b43 b27 (neg2 b25) b74 b33 b76 (neg2 b3) b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b42 : ¬ v 42 := u10x2 (d18582 v h) b5 b376 (neg2 b34) b2 b4 b43 b106 b33 b18
  have b50 : v 50 := u5x3 h.g35.c4471 b18 b127 b42 b235
  have b199 : v 199 := u5x3 h.g35.c4456 b18 b127 (neg2 b158) b235
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b35 : v 35 := u4x0 (d19531 v h) b5 (neg2 b199) b43
  have b53 : ¬ v 53 := u4x3 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b50)
  have b49 : v 49 := u10x5 (d18565 v h) b5 b235 (neg2 b37) b68 b42 (neg2 b34) b66 b106 b18
  have b51 : ¬ v 51 := u4x3 h.g7.c652 (neg2 b34) (neg2 b35) (neg2 b50)
  have b55 : v 55 := u5x3 h.g19.c2634 b51 b53 b74 b76
  exact u4x4 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b49) (neg2 b55)

theorem d19952 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 43 ∨ v 27 ∨ v 2 ∨ v 26 ∨ v 4 ∨ v 72 ∨ v 154 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : v 6 := u8x0 (d19933 v h) b27 b26 b4 b72 b154 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b76 : ¬ v 76 := u7x0 (d19932 v h) b26 b4 b72 b154 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b69 : v 69 := u7x4 (d12372 v h) b72 b18 b71 b26 (neg2 b17) (neg2 b25)
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b156 : ¬ v 156 := u5x0 (d19818 v h) (neg2 b69) b26 b74 b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b77 : v 77 := u8x0 (d19820 v h) (neg2 b6) b27 b80 (neg2 b69) (neg2 b43) b78 b106
  have b30 : v 30 := u5x2 h.g14.c1644 b26 (neg2 b77) b71 b72
  have b79 : ¬ v 79 := u5x3 h.g15.c1710 b27 (neg2 b77) b74 b76
  have b31 : v 31 := u5x3 h.g15.c1713 b27 (neg2 b77) b74 b76
  have b13 : ¬ v 13 := u4x1 h.g1.c82 (neg2 b11) (neg2 b30) (neg2 b31)
  have b8 : v 8 := u5x0 h.g11.c1228 (neg2 b69) (neg2 b70) b79 b80
  have b5 : v 5 := u4x3 (d7877 v h) b76 b74 b13
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d19953 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u6x0 (d19949 v h) b4 b72 b41 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b26 : ¬ v 26 := u6x0 (d19929 v h) b4 b72 b41 b74 b18
  have b76 : ¬ v 76 := u7x0 (d19932 v h) b26 b4 b72 b154 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : v 6 := u8x0 (d19933 v h) b27 b26 b4 b72 b154 b74 b18
  have b43 : v 43 := u7x0 (d19951 v h) b27 b4 b72 b41 b74 b18
  have b71 : v 71 := u10x0 (d19952 v h) (neg2 b43) b27 b2 b26 b4 b72 b154 b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b45 : v 45 := u5x1 (d17094 v h) (neg2 b244) (neg2 b88) b376 b377
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b75 : v 75 := u10x0 (d19826 v h) (neg2 b6) b80 b27 b76 (neg2 b71) (neg2 b43) b78 (neg2 b70) b74
  have b10 : ¬ v 10 := u4x1 h.g3.c295 (neg2 b6) (neg2 b43) (neg2 b45)
  have b8 : v 8 := u5x0 h.g12.c1258 b10 (neg2 b70) (neg2 b71) b80
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b73 : ¬ v 73 := u5x1 h.g13.c1466 b20 b78 (neg2 b75) b80
  have b111 : ¬ v 111 := u3x0 h.g22.c3179 (neg2 b75) b20
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b49 : ¬ v 49 := u7x0 (d11908 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b67 : v 67 := u11x0 (d18463 v h) b68 (neg2 b88) b41 (neg2 b43) b66 b49 b73 b74 b33 b76
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  exact u3x3 (d13988 v h) b5 b106 (neg2 b67)

theorem d19954 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 27 ∨ ¬ v 244 ∨ v 230 ∨ v 2 ∨ v 26 ∨ v 321 ∨ v 349 ∨ v 377 ∨ v 293 ∨ v 4 ∨ v 72 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b5 : v 5 := u5x0 (d18515 v h) b43 b266 b2 b6
  have b194 : v 194 := u5x3 h.g36.c4709 b6 b122 b43 b230
  have b199 : ¬ v 199 := u5x3 h.g37.c4712 b6 b122 b43 b230
  have b267 : ¬ v 267 := u3x0 h.g45.c6481 (neg2 b194) b18
  have b287 : ¬ v 287 := u3x0 h.g47.c6646 (neg2 b194) b26
  have b371 : ¬ v 371 := u3x0 h.g54.c7342 (neg2 b194) b26
  have b271 : ¬ v 271 := u3x0 h.g45.c6514 (neg2 b194) b26
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b127 : v 127 := u3x0 (d17361 v h) b266 b267
  have b132 : v 132 := u4x0 (d17377 v h) b271 b272 b270
  have b235 : ¬ v 235 := u7x0 (d9144 v h) b293 b321 b349 b377 (neg2 b127) b43
  have b305 : ¬ v 305 := u3x0 h.g48.c6797 (neg2 b127) b6
  have b7 : v 7 := u2x1 (d8049 v h) (neg2 b132)
  have b20 : v 20 := u5x0 h.g39.c5043 (neg2 b132) b163 b199 b235
  have b11 : v 11 := u5x3 (d16369 v h) (neg2 b194) b305 b4 b2
  have b308 : v 308 := u5x3 (d9995 v h) b4 (neg2 b194) b305 b2
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b30 : ¬ v 30 := u4x3 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b10 : v 10 := u3x2 h.g48.c6823 (neg2 b308) (neg2 b244)
  have b285 : ¬ v 285 := u3x0 h.g47.c6632 (neg2 b132) b28
  have b369 : ¬ v 369 := u3x0 h.g54.c7328 (neg2 b132) b28
  have b77 : ¬ v 77 := u6x2 (d16934 v h) (neg2 b248) b30 b286 b285 b287
  have b80 : ¬ v 80 := u6x4 (d17080 v h) (neg2 b248) b30 b371 b369 b370
  have b71 : v 71 := u8x1 (d15760 v h) (neg2 b10) b18 b72 b26 (neg2 b3) (neg2 b25) (neg2 b17)
  exact u5x5 h.g11.c1204 b8 b77 (neg2 b70) (neg2 b71) b80

theorem d19955 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 43 ∨ ¬ v 27 ∨ v 2 ∨ v 26 ∨ v 4 ∨ v 72 ∨ v 154 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b76 : ¬ v 76 := u7x0 (d19932 v h) b26 b4 b72 b154 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b69 : v 69 := u7x4 (d12372 v h) b72 b18 b71 b26 (neg2 b17) (neg2 b25)
  have b156 : ¬ v 156 := u5x0 (d19818 v h) (neg2 b69) b26 b74 b18
  have b75 : v 75 := u5x3 h.g11.c1147 b6 (neg2 b69) (neg2 b70) b76
  have b14 : v 14 := u5x3 h.g11.c1144 b6 (neg2 b69) b74 b76
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b73 : ¬ v 73 := u12x4 (d18523 v h) (neg2 b88) (neg2 b75) (neg2 b43) b2 b26 (neg2 b27) (neg2 b25) b74 b76 (neg2 b3) b18
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b49 : v 49 := u16x3 (d18464 v h) b4 (neg2 b43) b2 b31 (neg2 b75) b71 b73 b26 (neg2 b27) (neg2 b25) b74 b33 b76 (neg2 b17) b18
  exact u8x8 (d17421 v h) (neg2 b49) (neg2 b25) (neg2 b27) b74 (neg2 b14) b76 b73 (neg2 b3)

theorem d19956 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b189 : v 189 := u6x0 (d19844 v h) b4 b72 b41 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b26 : ¬ v 26 := u6x0 (d19929 v h) b4 b72 b41 b74 b18
  have b76 : ¬ v 76 := u7x0 (d19932 v h) b26 b4 b72 b154 b74 b18
  have b118 : ¬ v 118 := u4x0 (d19831 v h) b76 (neg2 b25) b18
  have b2 : ¬ v 2 := u6x0 (d19949 v h) b4 b72 b41 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b27 : v 27 := u6x0 (d19953 v h) b4 b72 b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b43 : v 43 := u14x0 (d19954 v h) (neg2 b27) (neg2 b244) b230 b2 b26 b321 b349 b377 b293 b4 b72 b74 b18
  have b71 : v 71 := u10x0 (d19955 v h) (neg2 b43) (neg2 b27) b2 b26 b4 b72 b154 b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b73 : v 73 := u4x3 (d17564 v h) b6 (neg2 b71) (neg2 b70)
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b69 : ¬ v 69 := u5x1 h.g11.c1150 b6 (neg2 b70) (neg2 b71) b76
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b75 : ¬ v 75 := u12x1 (d18523 v h) (neg2 b88) (neg2 b43) b2 (neg2 b73) b26 (neg2 b27) (neg2 b25) b74 b76 (neg2 b3) b18
  have b31 : ¬ v 31 := u9x0 (d18506 v h) (neg2 b88) b261 (neg2 b5) (neg2 b43) (neg2 b27) (neg2 b25) (neg2 b70) (neg2 b3)
  have b34 : ¬ v 34 := u15x4 (d18511 v h) (neg2 b88) b75 (neg2 b43) b4 b2 (neg2 b73) b26 (neg2 b27) (neg2 b25) b74 b118 b76 (neg2 b3) b18
  have b30 : v 30 := u5x2 h.g14.c1623 b26 b69 b31 b72
  have b194 : ¬ v 194 := u4x0 (d19501 v h) b34 b2 (neg2 b158)
  exact u8x8 (d18492 v h) (neg2 b30) b230 b194 b122 (neg2 b43) (neg2 b27) (neg2 b25) (neg2 b3)

theorem d19957 (v : Nat → Prop) (h : Inputs v) : v 122 ∨ v 34 ∨ v 198 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 19 ∨ v 6 ∨ v 43 ∨ v 27 ∨ v 26 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : ¬ v 122 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b230 : v 230 := u8x0 (d18652 v h) b122 b270 b266 b26 b6 b43 b27
  have b5 : ¬ v 5 := u10x5 (d18653 v h) b34 b122 (neg2 b158) b26 (neg2 b2) b6 b43 b27 b18
  have b194 : ¬ v 194 := u5x3 h.g36.c4595 b26 b34 (neg2 b158) (neg2 b230)
  have b50 : v 50 := u5x3 h.g36.c4598 b26 b34 (neg2 b158) (neg2 b230)
  have b204 : v 204 := u5x3 h.g36.c4592 b26 b34 (neg2 b158) (neg2 b230)
  have b199 : v 199 := u5x3 h.g35.c4511 b18 b34 (neg2 b158) (neg2 b230)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b51 : v 51 := u6x3 (d8516 v h) (neg2 b70) b6 b198 (neg2 b199) b5
  have b235 : ¬ v 235 := u5x4 h.g36.c4710 b6 b122 b43 b194
  have b59 : v 59 := u5x4 h.g37.c4711 b6 b122 b43 b194
  have b20 : v 20 := u5x0 h.g39.c5019 b127 b163 (neg2 b204) b235
  have b58 : ¬ v 58 := u4x2 h.g9.c764 (neg2 b50) (neg2 b51) (neg2 b59)
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b60 : ¬ v 60 := u4x3 h.g5.c490 (neg2 b19) (neg2 b20) (neg2 b59)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  exact u6x6 (d10187 v h) b57 b94 b383 b355 b60 (neg2 b204)

theorem d19958 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ v 79 ∨ ¬ v 75 ∨ v 78 ∨ v 26 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b118 : v 118 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : v 81 := u2x1 h.g23.c3226 (neg2 b118)
  have b77 : ¬ v 77 := u3x1 h.g23.c3230 (neg2 b118) b26
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  exact u8x8 (d15611 v h) b77 (neg2 b70) (neg2 b17) (neg2 b75) b78 b79 (neg2 b33) (neg2 b3)

theorem d19959 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 198 ∨ ¬ v 158 ∨ ¬ v 2 ∨ v 118 ∨ ¬ v 19 ∨ v 120 ∨ v 121 ∨ v 6 ∨ v 43 ∨ v 27 ∨ v 26 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b122 : v 122 := u12x0 (d19957 v h) b34 b198 (neg2 b158) (neg2 b2) (neg2 b19) b6 b43 b27 b26 b74 b18
  exact u5x5 (d16880 v h) b82 (neg2 b122) b121 b120 b118

theorem d19960 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 122 ∨ ¬ v 80 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 69 ∨ ¬ v 76 ∨ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 4 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b120 : ¬ v 120 := u5x0 (d19812 v h) (neg2 b69) b26 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b107 : v 107 := u4x1 (d17356 v h) b106 b6 (neg2 b69)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b19 : v 19 := u8x0 (d17479 v h) (neg2 b69) b160 b124 b196 b6 (neg2 b75) (neg2 b76)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b118 : ¬ v 118 := u8x0 (d19958 v h) b79 (neg2 b75) b78 b26 (neg2 b17) (neg2 b3) (neg2 b70)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b34 : v 34 := u14x0 (d19959 v h) b198 (neg2 b158) (neg2 b2) b118 (neg2 b19) b120 b121 b6 b43 b27 b26 b74 b18
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b73 : ¬ v 73 := u15x6 (d18656 v h) b122 (neg2 b4) (neg2 b158) b26 (neg2 b2) (neg2 b75) (neg2 b5) b6 b43 b27 (neg2 b25) b101 (neg2 b3) b18
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b31 : v 31 := u5x3 h.g14.c1687 b27 b73 b74 (neg2 b80)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b127 : ¬ v 127 := u6x2 (d17115 v h) b6 (neg2 b69) b124 b125 b126
  have b13 : v 13 := u6x5 (d15274 v h) (neg2 b76) b250 b214 b178 b23
  exact u9x9 (d18626 v h) b122 b26 (neg2 b2) (neg2 b13) b127 b6 b43 b27 b18

theorem d19961 (v : Nat → Prop) (h : Inputs v) : v 122 ∨ ¬ v 80 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 69 ∨ ¬ v 76 ∨ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 4 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : ¬ v 122 := fun z => rejected (Or.inl z)
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b120 : ¬ v 120 := u5x0 (d19812 v h) (neg2 b69) b26 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b107 : v 107 := u4x1 (d17356 v h) b106 b6 (neg2 b69)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b19 : v 19 := u8x0 (d17479 v h) (neg2 b69) b160 b124 b196 b6 (neg2 b75) (neg2 b76)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b118 : ¬ v 118 := u8x0 (d19958 v h) b79 (neg2 b75) b78 b26 (neg2 b17) (neg2 b3) (neg2 b70)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b34 : v 34 := u14x0 (d19959 v h) b198 (neg2 b158) (neg2 b2) b118 (neg2 b19) b120 b121 b6 b43 b27 b26 b74 b18
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b230 : v 230 := u8x0 (d18652 v h) b122 b270 b266 b26 b6 b43 b27
  have b5 : ¬ v 5 := u13x0 (d19960 v h) b122 (neg2 b80) (neg2 b158) (neg2 b2) (neg2 b69) (neg2 b76) b6 b43 b27 (neg2 b4) b74 b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b199 : v 199 := u5x3 h.g35.c4457 b18 b127 (neg2 b158) (neg2 b230)
  have b50 : v 50 := u5x3 h.g35.c4463 b18 b127 (neg2 b158) (neg2 b230)
  have b51 : v 51 := u6x3 (d8516 v h) (neg2 b70) b6 b198 (neg2 b199) b5
  exact u4x4 h.g7.c652 (neg2 b34) (neg2 b35) (neg2 b50) (neg2 b51)

theorem d19962 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 2 ∨ v 156 ∨ ¬ v 69 ∨ ¬ v 76 ∨ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 4 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b107 : v 107 := u4x1 (d17356 v h) b106 b6 (neg2 b69)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b118 : ¬ v 118 := u8x0 (d19958 v h) b79 (neg2 b75) b78 b26 (neg2 b17) (neg2 b3) (neg2 b70)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b19 : v 19 := u8x0 (d17479 v h) (neg2 b69) b160 b124 b196 b6 (neg2 b75) (neg2 b76)
  have b120 : ¬ v 120 := u5x0 (d19812 v h) (neg2 b69) b26 b74 b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b80 : v 80 := u7x4 (d19382 v h) (neg2 b86) (neg2 b2) (neg2 b42) (neg2 b4) b79 (neg2 b70)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b34 : v 34 := u14x0 (d19959 v h) b198 (neg2 b158) (neg2 b2) b118 (neg2 b19) b120 b121 b6 b43 b27 b26 b74 b18
  have b122 : v 122 := u12x0 (d19961 v h) (neg2 b80) (neg2 b158) (neg2 b2) (neg2 b69) (neg2 b76) b6 b43 b27 (neg2 b4) b74 b18
  have b369 : ¬ v 369 := u3x0 h.g54.c7326 (neg2 b122) b26
  have b267 : v 267 := u4x1 (d17366 v h) b266 (neg2 b122) b18
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b235 : ¬ v 235 := u7x6 (d9101 v h) b43 b376 b348 b320 b85 (neg2 b199)
  have b197 : v 197 := u6x5 (d17227 v h) b6 (neg2 b69) b196 (neg2 b199) b198
  have b230 : ¬ v 230 := u6x1 (d17082 v h) b26 b371 b369 (neg2 b80) b370
  have b50 : v 50 := u5x3 h.g35.c4489 b18 (neg2 b122) (neg2 b158) b235
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b35 : v 35 := u5x1 h.g37.c4766 b6 b43 (neg2 b199) b230
  have b51 : ¬ v 51 := u4x3 h.g7.c652 (neg2 b34) (neg2 b35) (neg2 b50)
  exact u3x3 h.g22.c3149 (neg2 b107) (neg2 b91) b51

theorem d19963 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 156 ∨ ¬ v 69 ∨ ¬ v 76 ∨ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 4 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u4x1 (d17356 v h) b106 b6 (neg2 b69)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b158 : ¬ v 158 := u12x0 (d19962 v h) (neg2 b2) b156 (neg2 b69) (neg2 b76) b6 b43 b27 (neg2 b4) b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b162 : v 162 := u5x3 (d17169 v h) b85 (neg2 b163) b161 b160
  have b80 : ¬ v 80 := u3x1 h.g26.c3519 (neg2 b162) b27
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b8 : v 8 := u5x0 h.g11.c1228 (neg2 b69) (neg2 b70) b79 b80
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  exact u4x4 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b4) (neg2 b8)

theorem d19964 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 76 ∨ v 6 ∨ v 43 ∨ v 27 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : v 4 := u5x0 (d19956 v h) b72 b41 b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b69 : v 69 := u7x4 (d12372 v h) b72 b18 b71 b26 (neg2 b17) (neg2 b25)
  have b156 : ¬ v 156 := u7x0 (d19811 v h) b71 b43 b26 b72 b74 b18
  have b107 : v 107 := u4x1 (d17356 v h) b106 b6 (neg2 b69)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b19 : v 19 := u8x0 (d17479 v h) (neg2 b69) b160 b124 b196 b6 (neg2 b75) (neg2 b76)
  have b2 : ¬ v 2 := u11x0 (d19963 v h) b156 (neg2 b69) (neg2 b76) b6 b43 b27 (neg2 b4) b41 b74 b18
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b68 : ¬ v 68 := u4x0 (d19693 v h) b71 (neg2 b4) b2
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b5 : v 5 := u5x0 (d18515 v h) b43 b266 b2 b6
  have b230 : v 230 := u8x0 (d18652 v h) b122 b270 b266 b26 b6 b43 b27
  have b22 : ¬ v 22 := u4x3 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b19)
  have b275 : v 275 := u3x0 (d17385 v h) b2 (neg2 b230)
  have b94 : v 94 := u5x0 (d16901 v h) b226 (neg2 b230) b228 b229
  have b21 : v 21 := u5x1 h.g12.c1428 b18 b22 b71 (neg2 b76)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  have b9 : ¬ v 9 := u4x1 h.g0.c43 (neg2 b5) (neg2 b19) (neg2 b21)
  have b331 : ¬ v 331 := u3x0 h.g51.c7014 (neg2 b208) b9
  have b59 : v 59 := u5x4 h.g37.c4711 b6 b122 b43 b194
  have b57 : ¬ v 57 := u4x2 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b58)
  have b67 : ¬ v 67 := u4x2 (d17386 v h) b2 (neg2 b230) b331
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  exact u5x5 h.g20.c2791 b57 b61 b66 b67 b68

theorem d19965 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 6 ∨ v 43 ∨ v 27 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : v 4 := u5x0 (d19956 v h) b72 b41 b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b71 : v 71 := u9x0 (d19964 v h) (neg2 b76) b6 b43 b27 b72 b41 b74 b18
  have b73 : v 73 := u4x3 (d17564 v h) b6 (neg2 b71) (neg2 b70)
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b69 : ¬ v 69 := u4x3 (d17356 v h) b106 b107 b6
  have b111 : v 111 := u5x1 (d16165 v h) b107 b27 b110 b106
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b139 : ¬ v 139 := u3x0 h.g24.c3369 (neg2 b76) b22
  have b176 : ¬ v 176 := u4x0 (d15219 v h) b22 b12 b18
  exact u8x8 (d14522 v h) (neg2 b73) b176 b12 b247 b139 b211 b22 (neg2 b71)

theorem d19966 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 6 ∨ v 43 ∨ v 27 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b76 : ¬ v 76 := u8x0 (d19965 v h) b6 b43 b27 b72 b41 b74 b18
  have b75 : v 75 := u7x0 (d18643 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b21 : ¬ v 21 := u8x0 (d18661 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b17) (neg2 b3)
  have b22 : v 22 := u5x2 h.g13.c1430 b18 b21 (neg2 b75) b72
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b73 : v 73 := u7x0 (d18630 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b118 : ¬ v 118 := u4x0 (d19831 v h) b76 (neg2 b25) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b4 : v 4 := u5x0 (d19956 v h) b72 b41 b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b69 : v 69 := u7x4 (d12372 v h) b72 b18 b71 b26 (neg2 b17) (neg2 b25)
  have b10 : ¬ v 10 := u8x0 (d15760 v h) b71 b18 b72 b26 (neg2 b3) (neg2 b25) (neg2 b17)
  have b77 : ¬ v 77 := u5x1 h.g14.c1644 b26 b30 b71 b72
  have b107 : v 107 := u4x1 (d17356 v h) b106 b6 (neg2 b69)
  have b14 : v 14 := u5x3 h.g11.c1144 b6 (neg2 b69) b74 b76
  have b80 : v 80 := u11x2 (d19819 v h) b6 b27 b76 (neg2 b69) b78 (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70) b74
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b33 : ¬ v 33 := u8x6 (d15611 v h) b77 (neg2 b70) (neg2 b17) (neg2 b75) b78 b79 (neg2 b3)
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b19 : v 19 := u10x6 (d16227 v h) (neg2 b73) (neg2 b75) b126 b162 b234 b198 b160 b196 b124
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b189 : v 189 := u7x4 (d18662 v h) b43 (neg2 b25) b33 b76 (neg2 b3) b18
  have b86 : v 86 := u13x0 (d16099 v h) b154 b179 b215 b251 (neg2 b14) (neg2 b75) b101 (neg2 b70) b18 b26 (neg2 b80) b118
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b5 : v 5 := u10x0 (d18629 v h) b6 b18 b43 b27 (neg2 b25) b74 b81 b76 (neg2 b3)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b11 : ¬ v 11 := u4x1 h.g0.c44 (neg2 b5) (neg2 b19) (neg2 b22)
  have b248 : v 248 := u4x0 (d16992 v h) (neg2 b86) b320 b321
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b274 : v 274 := u4x0 (d16913 v h) b275 (neg2 b248) b11
  exact u2x2 h.g46.c6537 (neg2 b274) b172

theorem d19967 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 43 ∨ v 27 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : v 4 := u5x0 (d19956 v h) b72 b41 b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b76 : ¬ v 76 := u8x0 (d19965 v h) b6 b43 b27 b72 b41 b74 b18
  have b21 : ¬ v 21 := u8x0 (d18661 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b17) (neg2 b3)
  have b75 : v 75 := u7x0 (d18643 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b22 : v 22 := u5x2 h.g13.c1430 b18 b21 (neg2 b75) b72
  have b71 : v 71 := u8x0 (d19966 v h) b6 b43 b27 b72 b41 b74 b18
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b69 : ¬ v 69 := u5x1 h.g11.c1150 b6 (neg2 b70) (neg2 b71) b76
  have b80 : v 80 := u11x1 (d19825 v h) b6 b27 b76 (neg2 b71) b78 (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70) b74
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  exact u9x9 (d16121 v h) (neg2 b22) b112 (neg2 b71) b69 b26 (neg2 b3) (neg2 b80) (neg2 b25) (neg2 b17)

theorem d19968 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 235 ∨ v 197 ∨ v 5 ∨ v 156 ∨ v 198 ∨ v 157 ∨ v 43 ∨ v 154 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b199 : v 199 := u5x3 h.g35.c4456 b18 b127 (neg2 b158) b235
  have b196 : ¬ v 196 := u3x0 h.g28.c3737 (neg2 b86) b43
  exact u5x5 (d17224 v h) b5 b196 (neg2 b199) b198 b197

theorem d19969 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 120 ∨ v 156 ∨ ¬ v 76 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 4 ∨ v 85 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b79 : ¬ v 79 := u5x4 (d17743 v h) b19 b5 b27 (neg2 b76)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b118 : ¬ v 118 := u8x0 (d19958 v h) b79 (neg2 b75) b78 b26 (neg2 b17) (neg2 b3) (neg2 b70)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b235 : ¬ v 235 := u4x1 (d17272 v h) b5 b233 b234
  have b158 : ¬ v 158 := u10x0 (d19968 v h) b235 b197 b5 b156 b198 b157 b43 b154 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b82 : v 82 := u5x0 (d16880 v h) (neg2 b122) b121 b120 b118
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b160 : v 160 := u5x4 (d17169 v h) b85 (neg2 b163) b161 b162
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  exact u3x3 h.g26.c3504 (neg2 b160) (neg2 b82) b35

theorem d19970 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ v 124 ∨ v 196 ∨ v 266 ∨ ¬ v 76 ∨ v 19 ∨ v 27 ∨ v 110 ∨ v 106 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b111 : v 111 := u5x1 (d16165 v h) b107 b27 b110 b106
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  exact u2x2 h.g45.c6479 (neg2 b267) b199

theorem d19971 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 79 ∨ ¬ v 75 ∨ v 196 ∨ ¬ v 158 ∨ v 156 ∨ ¬ v 76 ∨ v 19 ∨ v 27 ∨ v 78 ∨ v 154 ∨ v 101 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b77 : v 77 := u8x6 (d18945 v h) b156 b80 b79 b154 b157 (neg2 b158) b101
  have b34 : ¬ v 34 := u9x2 (d19372 v h) b157 b156 b78 b80 b79 b154 (neg2 b158) b101
  have b199 : ¬ v 199 := u7x3 (d18019 v h) b19 b27 (neg2 b77) b196 (neg2 b75) (neg2 b76)
  have b235 : ¬ v 235 := u5x2 (d17275 v h) (neg2 b77) b27 b233 b234
  exact u5x5 h.g35.c4510 b18 b34 (neg2 b158) b199 b235

theorem d19972 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 197 ∨ ¬ v 86 ∨ v 2 ∨ v 198 ∨ v 43 ∨ ¬ v 4 ∨ v 41 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b196 : ¬ v 196 := u3x0 h.g28.c3737 (neg2 b86) b43
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b189 : v 189 := u3x2 (d19729 v h) b2 b34
  have b50 : v 50 := u4x1 (d19498 v h) b34 (neg2 b158) b2
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b49 : ¬ v 49 := u4x2 h.g3.c309 (neg2 b3) (neg2 b4) (neg2 b50)
  have b235 : ¬ v 235 := u5x1 (d16996 v h) b43 (neg2 b86) b320 b321
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b199 : v 199 := u5x3 h.g35.c4510 b18 b34 (neg2 b158) b235
  exact u5x5 (d17225 v h) b89 b196 (neg2 b199) b198 b197

theorem d19974 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 76 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 4 ∨ v 85 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  exact u11x11 (d19969 v h) b5 b120 b156 (neg2 b76) (neg2 b6) b43 b27 (neg2 b4) b85 b74 b18

theorem d19975 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ v 266 ∨ ¬ v 158 ∨ v 157 ∨ ¬ v 76 ∨ v 19 ∨ v 43 ∨ v 27 ∨ v 110 ∨ v 26 ∨ v 154 ∨ v 106 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b77 : ¬ v 77 := u4x2 (d17357 v h) b106 b107 b27
  have b156 : ¬ v 156 := u5x0 (d18740 v h) b110 b26 b43 b77
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b196 : ¬ v 196 := u3x0 h.g28.c3737 (neg2 b86) b43
  have b124 : ¬ v 124 := u3x0 h.g23.c3272 (neg2 b86) b43
  exact u9x9 (d19970 v h) b107 b124 b196 b266 (neg2 b76) b19 b27 b110 b106

theorem d19976 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 76 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 4 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b5 : v 5 := u9x0 (d19974 v h) (neg2 b76) (neg2 b6) b43 b27 (neg2 b4) b85 b74 b18
  have b2 : ¬ v 2 := u4x0 h.g0.c8 (neg2 b5) (neg2 b4) (neg2 b6)
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b107 : v 107 := u12x0 (d19975 v h) b266 (neg2 b158) b157 (neg2 b76) b19 b43 b27 b110 b26 b154 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b34 : v 34 := u10x0 (d19972 v h) b197 (neg2 b86) b2 b198 b43 (neg2 b4) b41 (neg2 b3) b18
  have b196 : ¬ v 196 := u3x0 h.g28.c3737 (neg2 b86) b43
  have b124 : ¬ v 124 := u3x0 h.g23.c3272 (neg2 b86) b43
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : v 59 := u5x4 h.g38.c4849 b27 b35 b43 (neg2 b199)
  have b77 : ¬ v 77 := u7x2 (d18019 v h) b19 b27 (neg2 b199) b196 (neg2 b75) (neg2 b76)
  exact u6x6 (d14898 v h) b79 b78 (neg2 b6) (neg2 b59) b77 (neg2 b5)

theorem d19977 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 4 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b5 : v 5 := u9x0 (d19974 v h) (neg2 b76) (neg2 b6) b43 b27 (neg2 b4) b85 b74 b18
  have b2 : ¬ v 2 := u4x0 h.g0.c8 (neg2 b5) (neg2 b4) (neg2 b6)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b158 : ¬ v 158 := u9x0 (d19976 v h) (neg2 b76) (neg2 b6) b43 b27 (neg2 b4) b41 b74 b18
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  exact u2x2 (d12718 v h) b261 b158

theorem d19978 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 235 ∨ v 197 ∨ v 156 ∨ v 5 ∨ ¬ v 158 ∨ v 43 ∨ v 27 ∨ v 26 ∨ v 154 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  exact u10x10 (d19968 v h) (neg2 b158) b235 b197 b5 b156 b198 b157 b43 b154 b18

theorem d19979 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 158 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 4 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b76 : ¬ v 76 := u8x0 (d19977 v h) (neg2 b6) b43 b27 (neg2 b4) b41 b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b235 : ¬ v 235 := u7x6 (d9101 v h) b43 b376 b348 b320 b85 (neg2 b199)
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b51 : ¬ v 51 := u4x3 h.g3.c316 (neg2 b4) (neg2 b6) (neg2 b50)
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  have b53 : v 53 := u5x1 h.g19.c2634 b51 b74 b55 b76
  have b73 : v 73 := u5x1 h.g19.c2580 b51 b74 b55 b76
  have b10 : ¬ v 10 := u4x1 h.g3.c318 (neg2 b4) (neg2 b50) (neg2 b53)
  have b80 : ¬ v 80 := u11x0 (d19978 v h) b235 b197 b156 b5 (neg2 b158) b43 b27 b26 b154 b18
  have b8 : v 8 := u5x0 h.g11.c1246 b10 b78 b79 b80
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  exact u4x4 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d19980 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 158 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 4 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u9x0 (d19979 v h) (neg2 b158) (neg2 b6) b43 b27 (neg2 b4) b41 b74 b18
  have b76 : ¬ v 76 := u8x0 (d19977 v h) (neg2 b6) b43 b27 (neg2 b4) b41 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b77 : ¬ v 77 := u5x1 h.g15.c1707 b27 b74 b75 b76
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b111 : v 111 := u5x1 (d16165 v h) b107 b27 b110 b106
  have b156 : ¬ v 156 := u5x0 (d18740 v h) b110 b26 b43 b77
  have b80 : v 80 := u8x0 (d18718 v h) b78 (neg2 b6) b27 b43 b77 (neg2 b70) b106
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b34 : v 34 := u10x0 (d19972 v h) b197 (neg2 b86) b2 b198 b43 (neg2 b4) b41 (neg2 b3) b18
  have b35 : v 35 := u13x1 (d18618 v h) b75 (neg2 b5) (neg2 b34) (neg2 b158) b154 b26 (neg2 b6) b43 b27 b101 b74 b76
  exact u4x4 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34) (neg2 b35)

theorem d19981 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ ¬ v 75 ∨ ¬ v 158 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ v 26 ∨ v 72 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b77 : ¬ v 77 := u4x2 (d17357 v h) b106 b107 b27
  have b111 : v 111 := u5x1 (d16165 v h) b107 b27 b110 b106
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b80 : v 80 := u8x0 (d18718 v h) b78 (neg2 b6) b27 b43 b77 (neg2 b70) b106
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b20 : v 20 := u3x2 h.g22.c3179 (neg2 b111) (neg2 b75)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b69 : v 69 := u5x1 h.g14.c1620 b26 b30 (neg2 b79) b72
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b204 : ¬ v 204 := u6x4 (d17237 v h) b8 (neg2 b69) b203 b201 b202
  have b240 : ¬ v 240 := u6x2 (d17286 v h) b8 (neg2 b69) b239 b238 b237
  have b132 : ¬ v 132 := u6x5 (d17126 v h) b8 (neg2 b69) b131 b130 b129
  exact u5x5 h.g35.c4537 b26 b132 (neg2 b158) b204 b240

theorem d19982 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 5 ∨ v 10 ∨ v 79 ∨ ¬ v 6 ∨ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b8 : v 8 := u5x0 h.g11.c1246 b10 b78 b79 b80
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d19983 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 234 ∨ v 126 ∨ v 198 ∨ ¬ v 5 ∨ ¬ v 158 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 4 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inl z))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b75 : v 75 := u9x0 (d19980 v h) (neg2 b158) (neg2 b6) b43 b27 (neg2 b4) b41 b74 b18
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b2 : ¬ v 2 := u9x0 (d19979 v h) (neg2 b158) (neg2 b6) b43 b27 (neg2 b4) b41 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b76 : ¬ v 76 := u8x0 (d19977 v h) (neg2 b6) b43 b27 (neg2 b4) b41 b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b196 : ¬ v 196 := u3x0 h.g28.c3737 (neg2 b86) b43
  have b124 : ¬ v 124 := u3x0 h.g23.c3272 (neg2 b86) b43
  have b34 : v 34 := u10x0 (d19972 v h) b197 (neg2 b86) b2 b198 b43 (neg2 b4) b41 (neg2 b3) b18
  have b73 : v 73 := u17x0 (d18617 v h) (neg2 b4) (neg2 b5) (neg2 b34) b122 b226 b190 b154 b26 (neg2 b6) b43 b27 (neg2 b25) b74 b76 (neg2 b3) b18
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  exact u5x5 h.g35.c4456 b18 b127 (neg2 b158) b199 b235

theorem d19984 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 10 ∨ v 79 ∨ ¬ v 158 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 4 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u9x0 (d19980 v h) (neg2 b158) (neg2 b6) b43 b27 (neg2 b4) b41 b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b80 : v 80 := u6x0 (d19982 v h) (neg2 b5) b10 b79 (neg2 b6) b78
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b86 : ¬ v 86 := u13x0 (d19983 v h) b234 b126 b198 (neg2 b5) (neg2 b158) (neg2 b6) b43 b27 (neg2 b4) b41 b74 b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  exact u5x5 (d16887 v h) b86 b157 b156 (neg2 b158) b154

theorem d19986 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 317 ∨ ¬ v 22 ∨ v 21 ∨ ¬ v 5 ∨ ¬ v 107 ∨ ¬ v 75 ∨ v 274 ∨ v 76 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ v 78 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b189 : v 189 := u9x6 (d19833 v h) b43 (neg2 b6) b80 b27 b76 b78 b74 b18
  have b33 : ¬ v 33 := u6x4 (d15596 v h) b79 b78 (neg2 b17) b80 (neg2 b3)
  have b20 : v 20 := u5x0 h.g13.c1493 b21 b78 (neg2 b75) b80
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b318 : ¬ v 318 := u3x0 h.g49.c6902 (neg2 b189) b33
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b35 : ¬ v 35 := u10x0 (d18615 v h) b8 b12 b80 (neg2 b5) b78 (neg2 b6) b27 b74 b76
  have b248 : ¬ v 248 := u4x2 (d16913 v h) b274 b275 b11
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b82 : ¬ v 82 := u4x3 (d16985 v h) b248 b317 b318
  have b86 : ¬ v 86 := u4x1 (d16992 v h) b248 b320 b321
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : ¬ v 116 := u4x3 (d11926 v h) b41 b87 b86
  exact u3x3 (d17104 v h) b82 b116 b115

theorem d19987 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 158 ∨ v 43 ∨ v 27 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : v 4 := u5x0 (d19956 v h) b72 b41 b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b6 : v 6 := u7x0 (d19967 v h) b43 b27 b72 b41 b74 b18
  have b75 : v 75 := u9x0 (d19980 v h) (neg2 b158) (neg2 b6) b43 b27 (neg2 b4) b41 b74 b18
  have b107 : v 107 := u10x0 (d19981 v h) (neg2 b75) (neg2 b158) (neg2 b6) b43 b27 b26 b72 b74 b18
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b2 : ¬ v 2 := u9x0 (d19979 v h) (neg2 b158) (neg2 b6) b43 b27 (neg2 b4) b41 b74 b18
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b76 : ¬ v 76 := u8x0 (d19977 v h) (neg2 b6) b43 b27 (neg2 b4) b41 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b10 : v 10 := u11x1 (d19984 v h) (neg2 b5) b79 (neg2 b158) (neg2 b6) b43 b27 (neg2 b4) b41 b74 b18
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b22 : v 22 := u5x2 h.g13.c1430 b18 b21 (neg2 b75) b72
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b317 : ¬ v 317 := u2x0 h.g49.c6893 b176
  have b80 : v 80 := u16x0 (d19986 v h) b317 (neg2 b22) b21 (neg2 b5) (neg2 b107) (neg2 b75) b274 b76 (neg2 b6) b43 b27 b78 b41 b74 b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  exact u13x13 (d19983 v h) (neg2 b86) b234 b126 b198 (neg2 b5) (neg2 b158) (neg2 b6) b43 b27 (neg2 b4) b41 b74 b18

theorem d19988 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 43 ∨ v 27 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : v 4 := u5x0 (d19956 v h) b72 b41 b74 b18
  have b6 : v 6 := u7x0 (d19967 v h) b43 b27 b72 b41 b74 b18
  have b76 : ¬ v 76 := u8x0 (d19977 v h) (neg2 b6) b43 b27 (neg2 b4) b41 b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b2 : ¬ v 2 := u9x0 (d19979 v h) (neg2 b158) (neg2 b6) b43 b27 (neg2 b4) b41 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b75 : v 75 := u9x0 (d19980 v h) (neg2 b158) (neg2 b6) b43 b27 (neg2 b4) b41 b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b107 : v 107 := u10x0 (d19981 v h) (neg2 b75) (neg2 b158) (neg2 b6) b43 b27 b26 b72 b74 b18
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b5 : ¬ v 5 := u8x0 (d19987 v h) (neg2 b158) b43 b27 b72 b41 b74 b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b235 : ¬ v 235 := u7x6 (d9101 v h) b43 b376 b348 b320 b85 (neg2 b199)
  have b321 : ¬ v 321 := u3x0 h.g50.c6929 (neg2 b199) b43
  have b349 : ¬ v 349 := u3x0 h.g52.c7161 (neg2 b199) b43
  have b293 : ¬ v 293 := u3x0 h.g47.c6697 (neg2 b199) b43
  have b377 : ¬ v 377 := u3x0 h.g55.c7393 (neg2 b199) b43
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b35 : v 35 := u4x0 (d19531 v h) b5 (neg2 b199) b43
  have b80 : ¬ v 80 := u11x0 (d19978 v h) b235 b197 b156 b5 (neg2 b158) b43 b27 b26 b154 b18
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b34 : ¬ v 34 := u4x2 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b35)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b77 : v 77 := u8x5 (d18718 v h) b80 b78 (neg2 b6) b27 b43 (neg2 b70) b106
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b31 : v 31 := u5x3 h.g15.c1713 b27 (neg2 b77) b74 b76
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  have b44 : ¬ v 44 := u4x2 h.g1.c133 (neg2 b7) (neg2 b13) (neg2 b47)
  have b8 : v 8 := u5x0 h.g38.c4953 b122 b44 b194 b230
  have b240 : ¬ v 240 := u10x0 (d8951 v h) b293 b321 b349 b377 b320 b348 b376 b44 b292
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b204 : v 204 := u5x3 h.g36.c4591 b26 b34 (neg2 b158) b240
  exact u3x3 h.g45.c6482 (neg2 b267) (neg2 b204) b20

theorem d19989 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 27 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : v 4 := u5x0 (d19956 v h) b72 b41 b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b6 : v 6 := u7x0 (d19967 v h) b43 b27 b72 b41 b74 b18
  have b76 : ¬ v 76 := u8x0 (d19977 v h) (neg2 b6) b43 b27 (neg2 b4) b41 b74 b18
  have b118 : ¬ v 118 := u4x0 (d19831 v h) b76 (neg2 b25) b18
  have b158 : ¬ v 158 := u7x0 (d19988 v h) b43 b27 b72 b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b285 : ¬ v 285 := u3x0 h.g47.c6630 (neg2 b122) b26
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b42 : v 42 := u13x1 (d18589 v h) (neg2 b261) (neg2 b2) b26 (neg2 b6) b43 b27 (neg2 b25) b74 b118 b76 (neg2 b3) b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b73 : v 73 := u5x1 h.g18.c2255 b43 b74 b47 b76
  have b45 : v 45 := u5x1 h.g18.c2309 b43 b74 b47 b76
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b82 : v 82 := u16x8 (d18596 v h) (neg2 b261) b285 b111 (neg2 b73) (neg2 b75) b47 (neg2 b13) b127 b78 b26 b27 (neg2 b25) b118 (neg2 b17) b18
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b37 : ¬ v 37 := u4x1 h.g7.c626 (neg2 b34) (neg2 b42) (neg2 b45)
  exact u5x5 h.g16.c1984 b35 b37 b74 b39 b76

theorem d19990 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ ¬ v 76 ∨ v 6 ∨ v 27 ∨ v 26 ∨ v 72 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b69 : ¬ v 69 := u4x3 (d17356 v h) b106 b107 b6
  have b111 : v 111 := u5x1 (d16165 v h) b107 b27 b110 b106
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b139 : ¬ v 139 := u3x0 h.g24.c3369 (neg2 b76) b22
  have b176 : ¬ v 176 := u4x0 (d15219 v h) b22 b12 b18
  exact u8x8 (d14522 v h) (neg2 b73) b176 b12 b247 b139 b211 b22 (neg2 b71)

theorem d19991 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 42 ∨ ¬ v 19 ∨ v 71 ∨ ¬ v 76 ∨ ¬ v 43 ∨ ¬ v 4 ∨ v 72 ∨ v 41 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u4x0 h.g1.c120 (neg2 b5) (neg2 b42) (neg2 b43)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b68 : ¬ v 68 := u4x0 (d19693 v h) b71 (neg2 b4) b2
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b22 : ¬ v 22 := u4x3 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b19)
  have b21 : v 21 := u5x1 h.g12.c1428 b18 b22 b71 (neg2 b76)
  have b45 : ¬ v 45 := u4x3 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43)
  have b47 : v 47 := u5x3 h.g17.c2147 b41 b45 b66 b68
  have b14 : ¬ v 14 := u4x1 h.g3.c292 (neg2 b4) (neg2 b42) (neg2 b47)
  have b23 : ¬ v 23 := u4x1 h.g5.c437 (neg2 b19) (neg2 b43) (neg2 b47)
  have b13 : ¬ v 13 := u4x1 h.g1.c129 (neg2 b5) (neg2 b43) (neg2 b47)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  exact u7x7 (d11145 v h) b13 b214 b178 b250 b251 b215 b179

theorem d19992 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 158 ∨ v 6 ∨ v 27 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b43 : v 43 := u6x0 (d19989 v h) b27 b72 b41 b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : v 4 := u5x0 (d19956 v h) b72 b41 b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b107 : v 107 := u8x0 (d19990 v h) (neg2 b76) b6 b27 b26 b72 b74 b18
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b69 : v 69 := u7x4 (d12372 v h) b72 b18 b71 b26 (neg2 b17) (neg2 b25)
  have b10 : ¬ v 10 := u8x0 (d15760 v h) b71 b18 b72 b26 (neg2 b3) (neg2 b25) (neg2 b17)
  have b118 : ¬ v 118 := u8x0 (d19958 v h) b79 (neg2 b75) b78 b26 (neg2 b17) (neg2 b3) (neg2 b70)
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b19 : v 19 := u8x0 (d17479 v h) (neg2 b69) b160 b124 b196 b6 (neg2 b75) (neg2 b76)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b5 : ¬ v 5 := u11x0 (d19991 v h) (neg2 b42) (neg2 b19) b71 (neg2 b76) (neg2 b43) (neg2 b4) b72 b41 (neg2 b70) b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b34 : ¬ v 34 := u4x0 h.g7.c624 (neg2 b35) (neg2 b42) (neg2 b43)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b235 : ¬ v 235 := u4x3 (d16911 v h) b274 b275 b5
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b45 : v 45 := u5x2 h.g40.c5198 b10 b122 b194 (neg2 b244)
  have b53 : ¬ v 53 := u4x3 h.g8.c710 (neg2 b42) (neg2 b45) (neg2 b50)
  have b21 : ¬ v 21 := u4x1 h.g5.c435 (neg2 b19) (neg2 b43) (neg2 b45)
  have b37 : ¬ v 37 := u4x1 h.g7.c631 (neg2 b35) (neg2 b43) (neg2 b45)
  exact u5x5 h.g41.c5320 b21 b37 b163 b53 b235

theorem d19993 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ v 30 ∨ v 6 ∨ v 27 ∨ v 110 ∨ v 26 ∨ v 72 ∨ v 106 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : ¬ v 69 := u4x3 (d17356 v h) b106 b107 b6
  have b111 : v 111 := u5x1 (d16165 v h) b107 b27 b110 b106
  have b79 : ¬ v 79 := u5x3 h.g14.c1620 b26 b69 b30 b72
  exact u2x2 h.g22.c3176 (neg2 b111) b79

theorem d19994 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 6 ∨ v 27 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : v 4 := u5x0 (d19956 v h) b72 b41 b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b76 : ¬ v 76 := u8x0 (d19992 v h) (neg2 b158) b6 b27 b72 b41 b74 b18
  have b73 : v 73 := u7x0 (d18630 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b75 : v 75 := u7x0 (d18643 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b107 : v 107 := u8x0 (d19993 v h) b30 b6 b27 b110 b26 b72 b106
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b69 : v 69 := u7x4 (d12372 v h) b72 b18 b71 b26 (neg2 b17) (neg2 b25)
  have b77 : ¬ v 77 := u5x1 h.g14.c1644 b26 b30 b71 b72
  have b33 : ¬ v 33 := u8x6 (d15611 v h) b77 (neg2 b70) (neg2 b17) (neg2 b75) b78 b79 (neg2 b3)
  have b57 : ¬ v 57 := u7x0 (d19310 v h) b79 (neg2 b70) b78 (neg2 b17) (neg2 b3) b77
  have b14 : v 14 := u5x3 h.g11.c1144 b6 (neg2 b69) b74 b76
  have b80 : v 80 := u11x2 (d19819 v h) b6 b27 b76 (neg2 b69) b78 (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70) b74
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b143 : ¬ v 143 := u3x0 h.g25.c3395 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b47 : ¬ v 47 := u4x3 h.g3.c292 (neg2 b4) (neg2 b14) (neg2 b42)
  have b142 : ¬ v 142 := u3x0 h.g25.c3388 (neg2 b86) b47
  have b214 : ¬ v 214 := u3x0 h.g30.c3853 (neg2 b86) b47
  have b250 : ¬ v 250 := u3x0 h.g32.c4085 (neg2 b86) b47
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  have b216 : ¬ v 216 := u5x2 (d17261 v h) b23 (neg2 b73) b214 b215
  have b252 : ¬ v 252 := u4x1 (d17304 v h) b93 b251 b250
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b339 : ¬ v 339 := u2x0 h.g51.c7075 b216
  exact u5x5 (d17020 v h) b252 b337 b338 b339 (neg2 b75)

theorem d19995 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 6 ∨ v 27 ∨ v 26 ∨ v 72 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b76 : v 76 := u7x5 (d18643 v h) b75 b6 b27 (neg2 b25) b74 (neg2 b3)
  exact u8x8 (d19990 v h) b107 (neg2 b76) b6 b27 b26 b72 b74 b18

theorem d19996 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 34 ∨ ¬ v 19 ∨ v 71 ∨ ¬ v 76 ∨ v 199 ∨ v 194 ∨ v 158 ∨ v 6 ∨ ¬ v 43 ∨ ¬ v 4 ∨ v 72 ∨ v 41 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b42 : ¬ v 42 := u11x1 (d19991 v h) (neg2 b5) (neg2 b19) b71 (neg2 b76) (neg2 b43) (neg2 b4) b72 b41 (neg2 b70) b18
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b230 : ¬ v 230 := u5x4 h.g35.c4466 b18 b127 b42 b199
  exact u5x5 h.g37.c4745 b6 b35 b158 b194 b230

theorem d19997 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 6 ∨ v 27 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : v 4 := u5x0 (d19956 v h) b72 b41 b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b75 : v 75 := u7x0 (d19995 v h) b6 b27 b26 b72 b74 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b158 : ¬ v 158 := u7x0 (d19994 v h) b6 b27 b72 b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b43 : v 43 := u6x0 (d19989 v h) b27 b72 b41 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b107 : v 107 := u8x0 (d19990 v h) (neg2 b76) b6 b27 b26 b72 b74 b18
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b69 : v 69 := u7x4 (d12372 v h) b72 b18 b71 b26 (neg2 b17) (neg2 b25)
  have b10 : ¬ v 10 := u8x0 (d15760 v h) b71 b18 b72 b26 (neg2 b3) (neg2 b25) (neg2 b17)
  have b118 : ¬ v 118 := u8x0 (d19958 v h) b79 (neg2 b75) b78 b26 (neg2 b17) (neg2 b3) (neg2 b70)
  have b19 : v 19 := u8x0 (d17479 v h) (neg2 b69) b160 b124 b196 b6 (neg2 b75) (neg2 b76)
  have b82 : v 82 := u5x0 (d16880 v h) (neg2 b122) b121 b120 b118
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b5 : ¬ v 5 := u15x0 (d19996 v h) (neg2 b34) (neg2 b19) b71 (neg2 b76) b199 b194 b158 b6 (neg2 b43) (neg2 b4) b72 b41 (neg2 b70) b18
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b42 : ¬ v 42 := u4x2 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b43)
  have b230 : ¬ v 230 := u5x4 h.g35.c4466 b18 b127 b42 b199
  have b58 : v 58 := u5x1 (d8903 v h) b18 (neg2 b266) b199 b42
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b61 : ¬ v 61 := u4x3 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b58)
  have b45 : ¬ v 45 := u4x3 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b43)
  have b21 : ¬ v 21 := u4x1 h.g4.c407 (neg2 b19) (neg2 b35) (neg2 b37)
  exact u5x5 h.g40.c5280 b21 b127 b45 b199 b61

theorem d19998 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 27 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : v 4 := u5x0 (d19956 v h) b72 b41 b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b158 : ¬ v 158 := u7x0 (d19994 v h) b6 b27 b72 b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b75 : v 75 := u7x0 (d19995 v h) b6 b27 b26 b72 b74 b18
  have b76 : ¬ v 76 := u7x0 (d19997 v h) b6 b27 b72 b41 b74 b18
  have b73 : v 73 := u7x0 (d18630 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b107 : v 107 := u8x0 (d19993 v h) b30 b6 b27 b110 b26 b72 b106
  have b212 : ¬ v 212 := u3x1 h.g46.c6517 (neg2 b271) b30
  have b140 : ¬ v 140 := u3x1 h.g45.c6435 (neg2 b261) b12
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b69 : v 69 := u7x4 (d12372 v h) b72 b18 b71 b26 (neg2 b17) (neg2 b25)
  have b308 : v 308 := u6x2 (d16965 v h) b6 (neg2 b163) b305 b307 (neg2 b70)
  have b14 : v 14 := u5x3 h.g11.c1144 b6 (neg2 b69) b74 b76
  have b235 : ¬ v 235 := u3x1 h.g48.c6821 (neg2 b308) b6
  have b42 : ¬ v 42 := u8x1 (d18482 v h) (neg2 b14) b235 b199 b127 (neg2 b4) (neg2 b17) (neg2 b3)
  exact u5x5 h.g35.c4465 b18 b127 b42 b199 b235

theorem d19999 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 6 ∨ ¬ v 43 ∨ v 27 ∨ ¬ v 4 ∨ v 72 ∨ v 154 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b42 : ¬ v 42 := u4x2 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b43)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b77 : ¬ v 77 := u4x2 (d17357 v h) b106 b107 b27
  have b111 : v 111 := u5x1 (d16165 v h) b107 b27 b110 b106
  have b2 : ¬ v 2 := u4x0 h.g0.c8 (neg2 b5) (neg2 b4) (neg2 b6)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b71 : ¬ v 71 := u10x5 (d19826 v h) b75 (neg2 b6) b80 b27 b76 (neg2 b43) b78 (neg2 b70) b74
  have b69 : ¬ v 69 := u8x4 (d19820 v h) b77 (neg2 b6) b27 b80 (neg2 b43) b78 b106
  exact u7x7 (d12372 v h) b72 b18 b71 b26 b69 (neg2 b17) (neg2 b25)

theorem d20000 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 161 ∨ v 156 ∨ v 86 ∨ v 19 ∨ v 85 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b158 : ¬ v 158 := u5x3 (d16887 v h) b86 b157 b156 b154
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  exact u3x3 (d19857 v h) (neg2 b261) b266 b18

theorem d20001 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ v 80 ∨ ¬ v 75 ∨ ¬ v 6 ∨ ¬ v 43 ∨ v 27 ∨ v 26 ∨ v 72 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b77 : ¬ v 77 := u4x2 (d17357 v h) b106 b107 b27
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b79 : v 79 := u7x0 (d18720 v h) b80 (neg2 b5) (neg2 b6) b27 b77 (neg2 b70)
  have b69 : ¬ v 69 := u8x4 (d19820 v h) b77 (neg2 b6) b27 b80 (neg2 b43) b78 b106
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  exact u5x5 h.g14.c1620 b26 b69 b30 (neg2 b79) b72

theorem d20002 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 13 ∨ ¬ v 31 ∨ v 111 ∨ v 112 ∨ ¬ v 4 ∨ v 72 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b69 : v 69 := u7x4 (d12372 v h) b72 b18 b71 b26 (neg2 b17) (neg2 b25)
  have b30 : v 30 := u5x2 h.g14.c1644 b26 (neg2 b77) b71 b72
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b11 : ¬ v 11 := u4x0 h.g1.c82 (neg2 b13) (neg2 b30) (neg2 b31)
  have b2 : ¬ v 2 := u4x0 h.g0.c9 (neg2 b7) (neg2 b4) (neg2 b8)
  exact u4x4 (d7862 v h) b72 b71 b2 b11

theorem d20003 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 157 ∨ v 27 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : v 4 := u5x0 (d19956 v h) b72 b41 b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b43 : v 43 := u6x0 (d19989 v h) b27 b72 b41 b74 b18
  have b6 : v 6 := u6x0 (d19998 v h) b27 b72 b41 b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b75 : v 75 := u9x0 (d19999 v h) (neg2 b6) (neg2 b43) b27 (neg2 b4) b72 b154 b74 b18
  have b107 : v 107 := u10x0 (d20001 v h) b80 (neg2 b75) (neg2 b6) (neg2 b43) b27 b26 b72 b74 b18
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b42 : ¬ v 42 := u4x2 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b43)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b76 : ¬ v 76 := u7x0 (d20000 v h) b161 b156 b86 b19 b85 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b31 : v 31 := u5x3 h.g15.c1713 b27 (neg2 b77) b74 b76
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b5 : ¬ v 5 := u9x0 (d19839 v h) b14 b79 (neg2 b43) (neg2 b6) b80 (neg2 b88) b78 (neg2 b70)
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b71 : v 71 := u9x0 (d20002 v h) (neg2 b13) (neg2 b31) b111 b112 (neg2 b4) b72 b74 b18
  have b82 : v 82 := u12x6 (d19828 v h) (neg2 b157) b27 b76 (neg2 b71) (neg2 b43) (neg2 b2) b26 b72 b41 b74 b18
  have b34 : ¬ v 34 := u13x7 (d19840 v h) (neg2 b2) (neg2 b43) b80 (neg2 b88) b27 b76 (neg2 b71) b78 b72 b41 b74 b18
  exact u3x3 (d12727 v h) b34 b101 (neg2 b82)

theorem d20004 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 27 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b6 : v 6 := u6x0 (d19998 v h) b27 b72 b41 b74 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b4 : v 4 := u5x0 (d19956 v h) b72 b41 b74 b18
  have b43 : v 43 := u6x0 (d19989 v h) b27 b72 b41 b74 b18
  have b42 : ¬ v 42 := u4x2 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b43)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b75 : v 75 := u9x0 (d19999 v h) (neg2 b6) (neg2 b43) b27 (neg2 b4) b72 b154 b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b76 : ¬ v 76 := u7x0 (d20000 v h) b161 b156 b86 b19 b85 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b107 : v 107 := u10x0 (d20001 v h) b80 (neg2 b75) (neg2 b6) (neg2 b43) b27 b26 b72 b74 b18
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b31 : v 31 := u5x3 h.g15.c1713 b27 (neg2 b77) b74 b76
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b5 : ¬ v 5 := u9x0 (d19839 v h) b14 b79 (neg2 b43) (neg2 b6) b80 (neg2 b88) b78 (neg2 b70)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b2 : ¬ v 2 := u7x0 (d20003 v h) (neg2 b157) b27 b72 b41 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b235 : ¬ v 235 := u4x3 (d16911 v h) b274 b275 b5
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  have b10 : ¬ v 10 := u4x1 h.g3.c295 (neg2 b6) (neg2 b43) (neg2 b45)
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b44 : ¬ v 44 := u4x2 h.g1.c133 (neg2 b7) (neg2 b13) (neg2 b47)
  have b8 : v 8 := u5x0 h.g11.c1246 b10 b78 b79 b80
  have b52 : ¬ v 52 := u4x3 h.g3.c317 (neg2 b4) (neg2 b8) (neg2 b50)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  exact u5x5 h.g39.c5040 b20 b127 b44 b52 b235

theorem d20005 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b4 : v 4 := u5x0 (d19956 v h) b72 b41 b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b43 : v 43 := u6x0 (d19989 v h) b27 b72 b41 b74 b18
  have b6 : v 6 := u6x0 (d19998 v h) b27 b72 b41 b74 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b42 : ¬ v 42 := u4x2 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b43)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b75 : v 75 := u9x0 (d19999 v h) (neg2 b6) (neg2 b43) b27 (neg2 b4) b72 b154 b74 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b76 : ¬ v 76 := u7x0 (d20000 v h) b161 b156 b86 b19 b85 b18
  have b118 : ¬ v 118 := u4x0 (d19831 v h) b76 (neg2 b25) b18
  have b158 : ¬ v 158 := u6x0 (d20004 v h) b27 b72 b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b82 : v 82 := u9x1 (d18459 v h) (neg2 b261) b42 b85 b161 b120 b160 b118 b18
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b199 : ¬ v 199 := u4x3 (d19484 v h) b35 b5 (neg2 b163)
  have b235 : ¬ v 235 := u5x4 (d10513 v h) b35 b33 (neg2 b163) b5
  exact u5x5 h.g35.c4492 b18 (neg2 b122) b42 b199 b235

theorem d20006 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 125 ∨ v 161 ∨ v 197 ∨ ¬ v 73 ∨ v 160 ∨ v 124 ∨ v 196 ∨ v 19 ∨ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  exact u3x3 (d17361 v h) b127 b266 b267

theorem d20007 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 75 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b27 : v 27 := u5x0 (d20005 v h) b72 b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b4 : v 4 := u5x0 (d19956 v h) b72 b41 b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b69 : ¬ v 69 := u4x3 (d17356 v h) b106 b107 b6
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b76 : ¬ v 76 := u10x0 (d20006 v h) b125 b161 b197 (neg2 b73) b160 b124 b196 b19 b85
  have b10 : v 10 := u5x1 h.g11.c1174 b6 (neg2 b70) b75 b76
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b2 : ¬ v 2 := u8x3 (d18480 v h) b75 (neg2 b4) b43 b26 b6 b74 b76
  have b261 : ¬ v 261 := u13x0 (d18483 v h) b233 b197 b161 (neg2 b4) b43 (neg2 b73) b19 b6 b74 b76 (neg2 b3) b18
  have b45 : v 45 := u5x1 h.g18.c2303 b43 b74 b75 b76
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b42 : ¬ v 42 := u4x2 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b45)
  have b34 : ¬ v 34 := u10x3 (d18514 v h) b75 b43 (neg2 b4) b122 b6 b74 b76 (neg2 b17) (neg2 b3)
  have b199 : ¬ v 199 := u9x0 (d18417 v h) b376 b348 b320 b42 b85 b43 b122 b6
  have b230 : ¬ v 230 := u5x4 h.g35.c4502 b18 b34 b163 b199
  exact u8x8 (d18650 v h) b230 b42 b34 b122 (neg2 b158) b6 b43 b18

theorem d20008 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 43 ∨ v 76 ∨ v 75 ∨ v 6 ∨ v 26 ∨ ¬ v 4 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  exact u9x9 (d18502 v h) b75 b42 (neg2 b5) (neg2 b4) (neg2 b2) b26 b6 b74 b76

theorem d20009 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 156 ∨ v 75 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b43 : v 43 := u6x0 (d20007 v h) b75 b72 b41 b74 b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : v 4 := u5x0 (d19956 v h) b72 b41 b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b27 : v 27 := u5x0 (d20005 v h) b72 b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b69 : ¬ v 69 := u4x3 (d17356 v h) b106 b107 b6
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b76 : ¬ v 76 := u10x0 (d20006 v h) b125 b161 b197 (neg2 b73) b160 b124 b196 b19 b85
  have b2 : ¬ v 2 := u8x0 (d20008 v h) (neg2 b43) b76 b75 b6 b26 (neg2 b4) b74
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b10 : v 10 := u5x1 h.g11.c1174 b6 (neg2 b70) b75 b76
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b33 : ¬ v 33 := u6x4 (d15596 v h) b79 b78 (neg2 b17) b80 (neg2 b3)
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  have b189 : v 189 := u7x4 (d18526 v h) (neg2 b27) (neg2 b25) b33 b76 (neg2 b3) b18
  have b42 : ¬ v 42 := u4x2 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b45)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b46 : v 46 := u5x2 h.g17.c2189 b42 b69 (neg2 b87) b72
  have b252 : v 252 := u4x0 (d17041 v h) (neg2 b87) b348 b349
  have b30 : ¬ v 30 := u4x1 h.g6.c548 (neg2 b27) (neg2 b43) (neg2 b46)
  have b13 : v 13 := u4x3 (d16912 v h) b274 b275 (neg2 b252)
  have b31 : v 31 := u5x3 h.g14.c1623 b26 b69 b30 b72
  exact u4x4 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27) (neg2 b31)

theorem d20010 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 158 ∨ v 75 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b43 : v 43 := u6x0 (d20007 v h) b75 b72 b41 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b27 : v 27 := u5x0 (d20005 v h) b72 b41 b74 b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : v 4 := u5x0 (d19956 v h) b72 b41 b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b20 : v 20 := u5x0 (d17375 v h) (neg2 b73) b110 b111 b112
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b202 : ¬ v 202 := u3x0 h.g29.c3778 (neg2 b87) b44
  have b238 : ¬ v 238 := u3x0 h.g32.c4010 (neg2 b87) b44
  have b130 : ¬ v 130 := u3x0 h.g24.c3313 (neg2 b87) b44
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b80 : v 80 := u7x0 (d20009 v h) (neg2 b156) b75 b72 b41 b74 b18
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b204 : ¬ v 204 := u6x5 (d15065 v h) b28 b201 b202 (neg2 b80) (neg2 b77)
  have b240 : ¬ v 240 := u6x2 (d17283 v h) (neg2 b77) b28 b239 b238 b237
  have b132 : ¬ v 132 := u6x5 (d17123 v h) (neg2 b77) b28 b131 b130 b129
  exact u5x5 h.g35.c4537 b26 b132 (neg2 b158) b204 b240

theorem d20011 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 79 ∨ ¬ v 158 ∨ v 75 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : v 4 := u5x0 (d19956 v h) b72 b41 b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b27 : v 27 := u5x0 (d20005 v h) b72 b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b69 : ¬ v 69 := u4x3 (d17356 v h) b106 b107 b6
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b20 : v 20 := u5x0 (d17375 v h) (neg2 b73) b110 b111 b112
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b130 : ¬ v 130 := u3x0 h.g24.c3310 (neg2 b71) b8
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b43 : v 43 := u6x0 (d20007 v h) b75 b72 b41 b74 b18
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b156 : ¬ v 156 := u7x0 (d20010 v h) (neg2 b158) b75 b72 b41 b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b76 : ¬ v 76 := u10x0 (d20006 v h) b125 b161 b197 (neg2 b73) b160 b124 b196 b19 b85
  have b2 : ¬ v 2 := u8x0 (d20008 v h) (neg2 b43) b76 b75 b6 b26 (neg2 b4) b74
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b10 : v 10 := u5x1 h.g11.c1174 b6 (neg2 b70) b75 b76
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b33 : ¬ v 33 := u6x4 (d15596 v h) b79 b78 (neg2 b17) b80 (neg2 b3)
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b189 : v 189 := u7x4 (d18526 v h) (neg2 b27) (neg2 b25) b33 b76 (neg2 b3) b18
  have b42 : ¬ v 42 := u4x2 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b45)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b240 : ¬ v 240 := u10x0 (d8951 v h) b293 b321 b349 b377 b320 b348 b376 b44 b292
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b194 : v 194 := u5x3 h.g38.c4953 b8 b122 b44 b230
  have b132 : v 132 := u5x1 h.g36.c4540 b26 (neg2 b158) (neg2 b194) b240
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b131 : v 131 := u5x1 (d17120 v h) b81 b130 b129 (neg2 b132)
  exact u3x3 h.g24.c3321 (neg2 b131) (neg2 b88) b44

theorem d20012 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 158 ∨ v 75 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : v 4 := u5x0 (d19956 v h) b72 b41 b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b27 : v 27 := u5x0 (d20005 v h) b72 b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b69 : ¬ v 69 := u4x3 (d17356 v h) b106 b107 b6
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b20 : v 20 := u5x0 (d17375 v h) (neg2 b73) b110 b111 b112
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b202 : ¬ v 202 := u3x0 h.g29.c3774 (neg2 b71) b8
  have b130 : ¬ v 130 := u3x0 h.g24.c3310 (neg2 b71) b8
  have b238 : ¬ v 238 := u3x0 h.g31.c4006 (neg2 b71) b8
  have b80 : v 80 := u8x0 (d20011 v h) b79 (neg2 b158) b75 b72 b41 b74 b18
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b204 : ¬ v 204 := u6x5 (d15065 v h) b28 b201 b202 (neg2 b80) (neg2 b77)
  have b240 : ¬ v 240 := u6x2 (d17283 v h) (neg2 b77) b28 b239 b238 b237
  have b132 : ¬ v 132 := u6x5 (d17123 v h) (neg2 b77) b28 b131 b130 b129
  exact u5x5 h.g35.c4537 b26 b132 (neg2 b158) b204 b240

theorem d20013 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ v 2 ∨ ¬ v 43 ∨ ¬ v 10 ∨ v 69 ∨ ¬ v 5 ∨ ¬ v 27 ∨ ¬ v 4 ∨ v 72 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c548 (neg2 b27) (neg2 b30) (neg2 b43)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b68 : ¬ v 68 := u4x0 (d13560 v h) b12 b11 b2
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b47 : ¬ v 47 := u4x3 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b43)
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b42 : v 42 := u5x0 h.g17.c2192 b69 b46 b47 b72
  exact u4x4 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42) (neg2 b45)

theorem d20014 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b27 : v 27 := u5x0 (d20005 v h) b72 b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b4 : v 4 := u5x0 (d19956 v h) b72 b41 b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b69 : ¬ v 69 := u4x3 (d17356 v h) b106 b107 b6
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b76 : ¬ v 76 := u10x0 (d20006 v h) b125 b161 b197 (neg2 b73) b160 b124 b196 b19 b85
  have b10 : v 10 := u5x1 h.g11.c1174 b6 (neg2 b70) b75 b76
  have b43 : v 43 := u6x0 (d20007 v h) b75 b72 b41 b74 b18
  have b2 : ¬ v 2 := u8x0 (d20008 v h) (neg2 b43) b76 b75 b6 b26 (neg2 b4) b74
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b30 : ¬ v 30 := u12x0 (d20013 v h) b2 (neg2 b43) (neg2 b10) b69 (neg2 b5) (neg2 b27) (neg2 b4) b72 b41 (neg2 b3) (neg2 b25)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b79 : ¬ v 79 := u5x3 h.g14.c1620 b26 b69 b30 b72
  have b158 : v 158 := u2x1 (d12718 v h) b261
  exact u7x7 (d20012 v h) b79 (neg2 b158) b75 b72 b41 b74 b18

theorem d20015 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 75 ∨ v 19 ∨ v 6 ∨ v 26 ∨ v 72 ∨ v 85 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b69 : ¬ v 69 := u8x1 (d17479 v h) b19 b160 b124 b196 b6 (neg2 b75) (neg2 b76)
  have b73 : ¬ v 73 := u10x4 (d20006 v h) (neg2 b76) b125 b161 b197 b160 b124 b196 b19 b85
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  exact u4x4 (d17564 v h) b6 (neg2 b71) (neg2 b70) b73

theorem d20016 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ v 79 ∨ ¬ v 5 ∨ v 43 ∨ ¬ v 158 ∨ ¬ v 75 ∨ ¬ v 27 ∨ ¬ v 4 ∨ v 72 ∨ v 154 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b69 : ¬ v 69 := u4x3 (d17356 v h) b106 b107 b6
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b31 : v 31 := u8x1 (d12305 v h) b72 b18 b26 (neg2 b77) (neg2 b75) (neg2 b73) (neg2 b25)
  have b80 : ¬ v 80 := u9x6 (d16121 v h) (neg2 b22) b112 (neg2 b71) b69 b26 (neg2 b3) (neg2 b25) (neg2 b17)
  have b11 : ¬ v 11 := u6x2 (d18416 v h) b111 b110 (neg2 b22) b112 (neg2 b73)
  have b13 : ¬ v 13 := u4x1 h.g0.c73 (neg2 b5) (neg2 b27) (neg2 b31)
  have b33 : ¬ v 33 := u6x4 (d15596 v h) b79 b78 (neg2 b17) b80 (neg2 b3)
  have b2 : v 2 := u4x3 (d7868 v h) b72 b13 b11
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b88 : ¬ v 88 := u12x0 (d18484 v h) (neg2 b158) b233 b197 b125 b43 (neg2 b73) b124 b196 b19 b81 b18
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  exact u7x7 (d19382 v h) (neg2 b86) (neg2 b2) (neg2 b42) (neg2 b4) b80 b79 (neg2 b70)

theorem d20017 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 79 ∨ ¬ v 5 ∨ v 43 ∨ ¬ v 158 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : v 4 := u5x0 (d19956 v h) b72 b41 b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b27 : v 27 := u5x0 (d20005 v h) b72 b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b75 : v 75 := u5x0 (d20014 v h) b72 b41 b74 b18
  have b107 : v 107 := u12x0 (d20016 v h) b79 (neg2 b5) b43 (neg2 b158) (neg2 b75) (neg2 b27) (neg2 b4) b72 b154 b74 b18
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b10 : ¬ v 10 := u8x0 (d15760 v h) b71 b18 b72 b26 (neg2 b3) (neg2 b25) (neg2 b17)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b76 : ¬ v 76 := u9x0 (d20015 v h) (neg2 b75) b19 b6 b26 b72 b85 b74 b18
  have b69 : v 69 := u7x4 (d12372 v h) b72 b18 b71 b26 (neg2 b17) (neg2 b25)
  have b14 : v 14 := u5x3 h.g11.c1144 b6 (neg2 b69) b74 b76
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b73 : v 73 := u7x0 (d19948 v h) (neg2 b27) (neg2 b2) b76 b26 b74 b18
  have b77 : ¬ v 77 := u8x4 (d12305 v h) b72 b31 b18 b26 (neg2 b75) (neg2 b73) (neg2 b25)
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b33 : ¬ v 33 := u8x6 (d15611 v h) b77 (neg2 b70) (neg2 b17) (neg2 b75) b78 b79 (neg2 b3)
  have b57 : ¬ v 57 := u7x0 (d19310 v h) b79 (neg2 b70) b78 (neg2 b17) (neg2 b3) b77
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  have b189 : v 189 := u7x4 (d18662 v h) b43 (neg2 b25) b33 b76 (neg2 b3) b18
  have b328 : ¬ v 328 := u3x0 h.g50.c6985 (neg2 b189) b57
  have b356 : ¬ v 356 := u3x0 h.g53.c7217 (neg2 b189) b57
  have b384 : ¬ v 384 := u3x0 h.g56.c7449 (neg2 b189) b57
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b58 : v 58 := u6x0 (d9168 v h) b356 b328 b384 b57 (neg2 b158)
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b63 : ¬ v 63 := u4x3 h.g4.c348 (neg2 b4) (neg2 b14) (neg2 b58)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b45 : v 45 := u5x1 (d16997 v h) (neg2 b244) (neg2 b86) b320 b321
  have b61 : v 61 := u5x1 h.g21.c2959 b59 b74 b63 b76
  exact u4x4 h.g8.c738 (neg2 b42) (neg2 b45) (neg2 b58) (neg2 b61)

theorem d20018 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 5 ∨ v 43 ∨ ¬ v 158 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : v 4 := u5x0 (d19956 v h) b72 b41 b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b27 : v 27 := u5x0 (d20005 v h) b72 b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b75 : v 75 := u5x0 (d20014 v h) b72 b41 b74 b18
  have b76 : ¬ v 76 := u9x0 (d20015 v h) (neg2 b75) b19 b6 b26 b72 b85 b74 b18
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b107 : v 107 := u12x0 (d20016 v h) b79 (neg2 b5) b43 (neg2 b158) (neg2 b75) (neg2 b27) (neg2 b4) b72 b154 b74 b18
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b2 : ¬ v 2 := u9x0 (d20017 v h) b79 (neg2 b5) b43 (neg2 b158) b72 b41 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b30 : ¬ v 30 := u4x3 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27)
  have b77 : ¬ v 77 := u5x1 h.g14.c1644 b26 b30 b71 b72
  have b33 : ¬ v 33 := u8x6 (d15611 v h) b77 (neg2 b70) (neg2 b17) (neg2 b75) b78 b79 (neg2 b3)
  have b49 : ¬ v 49 := u7x0 (d19312 v h) b79 (neg2 b70) b78 (neg2 b17) (neg2 b3) b77
  have b57 : ¬ v 57 := u7x0 (d19310 v h) b79 (neg2 b70) b78 (neg2 b17) (neg2 b3) b77
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b189 : v 189 := u7x4 (d18662 v h) b43 (neg2 b25) b33 b76 (neg2 b3) b18
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b328 : ¬ v 328 := u3x0 h.g50.c6985 (neg2 b189) b57
  have b356 : ¬ v 356 := u3x0 h.g53.c7217 (neg2 b189) b57
  have b384 : ¬ v 384 := u3x0 h.g56.c7449 (neg2 b189) b57
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b73 : v 73 := u15x6 (d18462 v h) b43 b2 b89 b233 b197 b125 b26 b6 (neg2 b25) b74 b81 b76 (neg2 b3) b18
  have b153 : ¬ v 153 := u5x1 (d8702 v h) b57 b356 b328 b384
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b34 : ¬ v 34 := u12x1 (d18517 v h) b43 b2 (neg2 b73) b26 (neg2 b27) (neg2 b25) b74 b33 b76 (neg2 b3) b18
  have b194 : ¬ v 194 := u4x1 (d16812 v h) b2 b34 b153
  exact u5x5 h.g36.c4709 b6 b122 b43 b194 b230

theorem d20019 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 274 ∨ v 13 ∨ v 21 ∨ v 176 ∨ v 77 ∨ ¬ v 22 ∨ ¬ v 73 ∨ ¬ v 2 ∨ v 43 ∨ v 266 ∨ ¬ v 158 ∨ v 156 ∨ ¬ v 75 ∨ v 19 ∨ v 6 ∨ v 78 ∨ v 154 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b157 : v 157 := u10x6 (d19017 v h) b154 b156 (neg2 b7) b80 b78 (neg2 b2) (neg2 b158) b77 b101
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b267 : ¬ v 267 := u7x0 (d18429 v h) b11 b176 b274 b21 b6 (neg2 b70)
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b127 : v 127 := u3x0 (d17361 v h) b266 b267
  exact u6x6 (d17117 v h) b19 (neg2 b73) (neg2 b127) b124 b125 b126

theorem d20020 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 79 ∨ v 43 ∨ ¬ v 158 ∨ v 76 ∨ ¬ v 75 ∨ ¬ v 27 ∨ ¬ v 4 ∨ v 72 ∨ v 154 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b73 : v 73 := u7x0 (d19948 v h) (neg2 b27) (neg2 b2) b76 b26 b74 b18
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b69 : v 69 := u5x1 h.g14.c1620 b26 b30 (neg2 b79) b72
  have b138 : ¬ v 138 := u3x0 h.g24.c3362 (neg2 b79) b30
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b29 : v 29 := u5x1 h.g14.c1674 b26 b30 (neg2 b79) b72
  have b77 : ¬ v 77 := u5x1 h.g14.c1647 b26 b30 (neg2 b79) b72
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b14 : v 14 := u5x3 h.g11.c1144 b6 (neg2 b69) b74 b76
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b80 : v 80 := u19x0 (d20019 v h) b274 b13 b21 b176 b77 (neg2 b22) (neg2 b73) (neg2 b2) b43 b266 (neg2 b158) b156 (neg2 b75) b19 b6 b78 b154 b101
  have b247 : ¬ v 247 := u3x0 h.g32.c4066 (neg2 b80) b30
  have b139 : ¬ v 139 := u3x0 h.g24.c3370 (neg2 b80) b30
  have b211 : ¬ v 211 := u3x0 h.g30.c3834 (neg2 b80) b30
  have b248 : ¬ v 248 := u5x2 (d17298 v h) b12 (neg2 b69) b246 b247
  have b140 : ¬ v 140 := u5x2 (d17139 v h) b12 (neg2 b69) b139 b138
  have b212 : ¬ v 212 := u5x2 (d17251 v h) b12 (neg2 b69) b211 b210
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d20021 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 11 ∨ v 68 ∨ v 77 ∨ ¬ v 29 ∨ ¬ v 22 ∨ ¬ v 73 ∨ v 2 ∨ v 43 ∨ v 261 ∨ ¬ v 75 ∨ v 6 ∨ ¬ v 27 ∨ v 78 ∨ v 26 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b49 : ¬ v 49 := u7x0 (d19306 v h) b80 b78 (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b7 : ¬ v 7 := u4x0 h.g0.c48 (neg2 b11) (neg2 b20) (neg2 b22)
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b51 : ¬ v 51 := u4x2 h.g6.c575 (neg2 b27) (neg2 b29) (neg2 b53)
  have b230 : v 230 := u5x4 h.g37.c4715 b6 b122 b43 b51
  have b275 : v 275 := u3x0 (d17385 v h) b2 (neg2 b230)
  have b204 : v 204 := u5x3 h.g35.c4529 b26 b132 b168 (neg2 b230)
  exact u3x3 h.g46.c6549 (neg2 b275) (neg2 b204) b7

theorem d20022 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 2 ∨ ¬ v 79 ∨ v 43 ∨ v 261 ∨ v 76 ∨ ¬ v 75 ∨ ¬ v 27 ∨ ¬ v 4 ∨ v 72 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b69 : v 69 := u5x1 h.g14.c1620 b26 b30 (neg2 b79) b72
  have b138 : ¬ v 138 := u3x0 h.g24.c3362 (neg2 b79) b30
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b29 : v 29 := u5x1 h.g14.c1674 b26 b30 (neg2 b79) b72
  have b77 : ¬ v 77 := u5x1 h.g14.c1647 b26 b30 (neg2 b79) b72
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b71 : ¬ v 71 := u5x3 h.g11.c1141 b6 (neg2 b69) b74 b76
  have b68 : ¬ v 68 := u4x0 (d19693 v h) b71 (neg2 b4) b2
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b80 : v 80 := u18x0 (d20021 v h) (neg2 b11) b68 b77 (neg2 b29) (neg2 b22) (neg2 b73) b2 b43 b261 (neg2 b75) b6 (neg2 b27) b78 b26 (neg2 b17) (neg2 b3) (neg2 b70)
  have b247 : ¬ v 247 := u3x0 h.g32.c4066 (neg2 b80) b30
  have b139 : ¬ v 139 := u3x0 h.g24.c3370 (neg2 b80) b30
  have b211 : ¬ v 211 := u3x0 h.g30.c3834 (neg2 b80) b30
  have b248 : ¬ v 248 := u5x2 (d17298 v h) b12 (neg2 b69) b246 b247
  have b140 : ¬ v 140 := u5x2 (d17139 v h) b12 (neg2 b69) b139 b138
  have b212 : ¬ v 212 := u5x2 (d17251 v h) b12 (neg2 b69) b211 b210
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d20023 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 43 ∨ ¬ v 158 ∨ v 76 ∨ ¬ v 75 ∨ ¬ v 27 ∨ ¬ v 4 ∨ v 72 ∨ v 154 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b2 : ¬ v 2 := u12x0 (d20020 v h) (neg2 b79) b43 (neg2 b158) b76 (neg2 b75) (neg2 b27) (neg2 b4) b72 b154 b74 b18
  have b73 : ¬ v 73 := u12x0 (d20022 v h) b2 (neg2 b79) b43 b261 b76 (neg2 b75) (neg2 b27) (neg2 b4) b72 b74 b18
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b49 : ¬ v 49 := u8x0 (d17421 v h) (neg2 b25) (neg2 b27) b74 (neg2 b14) b76 b73 (neg2 b3)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  exact u15x15 (d18462 v h) b43 b2 b89 b233 b197 b125 b73 b26 b6 (neg2 b25) b74 b81 b76 (neg2 b3) b18

theorem d20024 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 158 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : v 4 := u5x0 (d19956 v h) b72 b41 b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b27 : v 27 := u5x0 (d20005 v h) b72 b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b75 : v 75 := u5x0 (d20014 v h) b72 b41 b74 b18
  have b76 : ¬ v 76 := u9x0 (d20015 v h) (neg2 b75) b19 b6 b26 b72 b85 b74 b18
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b79 : ¬ v 79 := u11x0 (d20023 v h) b43 (neg2 b158) b76 (neg2 b75) (neg2 b27) (neg2 b4) b72 b154 b74 b18
  have b5 : ¬ v 5 := u8x1 (d20018 v h) b79 b43 (neg2 b158) b72 b41 b74 b18
  have b2 : v 2 := u5x3 (d18515 v h) b5 b43 b266 b6
  exact u11x11 (d18481 v h) b5 (neg2 b4) (neg2 b2) b26 b19 b6 (neg2 b25) b74 b76 (neg2 b17) b18

theorem d20025 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 43 ∨ ¬ v 158 ∨ v 76 ∨ ¬ v 75 ∨ ¬ v 27 ∨ v 26 ∨ v 72 ∨ v 154 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b73 : v 73 := u7x0 (d19948 v h) (neg2 b27) (neg2 b2) b76 b26 b74 b18
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b88 : ¬ v 88 := u14x2 (d18521 v h) b72 (neg2 b5) (neg2 b75) (neg2 b43) b261 (neg2 b73) b26 (neg2 b27) (neg2 b25) b74 b76 (neg2 b3) b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  exact u5x5 (d16887 v h) b86 b157 b156 (neg2 b158) b154

theorem d20026 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 5 ∨ v 79 ∨ ¬ v 43 ∨ ¬ v 158 ∨ v 76 ∨ ¬ v 75 ∨ ¬ v 27 ∨ ¬ v 4 ∨ v 72 ∨ v 154 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b2 : ¬ v 2 := u12x0 (d20025 v h) (neg2 b5) (neg2 b43) (neg2 b158) b76 (neg2 b75) (neg2 b27) b26 b72 b154 b74 b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b88 : ¬ v 88 := u14x2 (d18521 v h) b72 (neg2 b5) (neg2 b75) (neg2 b43) b261 (neg2 b73) b26 (neg2 b27) (neg2 b25) b74 b76 (neg2 b3) b18
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b71 : v 71 := u16x0 (d18525 v h) (neg2 b5) (neg2 b42) b30 b72 (neg2 b43) (neg2 b4) b2 b26 b6 (neg2 b27) (neg2 b25) b74 b76 (neg2 b17) b18
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b69 : ¬ v 69 := u5x1 h.g11.c1150 b6 (neg2 b70) (neg2 b71) b76
  have b10 : v 10 := u5x1 h.g11.c1168 b6 b74 (neg2 b71) b76
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b80 : ¬ v 80 := u9x6 (d16121 v h) (neg2 b22) b112 (neg2 b71) b69 b26 (neg2 b3) (neg2 b25) (neg2 b17)
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b44 : v 44 := u5x0 h.g18.c2384 b45 b78 b79 b80
  exact u4x4 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43) (neg2 b44)

theorem d20027 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 79 ∨ ¬ v 43 ∨ ¬ v 158 ∨ v 76 ∨ ¬ v 75 ∨ ¬ v 27 ∨ ¬ v 4 ∨ v 72 ∨ v 154 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b2 : ¬ v 2 := u12x0 (d20025 v h) (neg2 b5) (neg2 b43) (neg2 b158) b76 (neg2 b75) (neg2 b27) b26 b72 b154 b74 b18
  have b73 : ¬ v 73 := u13x0 (d20026 v h) (neg2 b5) b79 (neg2 b43) (neg2 b158) b76 (neg2 b75) (neg2 b27) (neg2 b4) b72 b154 b74 b18
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b30 : ¬ v 30 := u4x3 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27)
  have b29 : v 29 := u5x1 h.g14.c1677 b26 b30 b31 b72
  have b42 : ¬ v 42 := u16x2 (d18525 v h) b71 (neg2 b5) b30 b72 (neg2 b43) (neg2 b4) b2 b26 b6 (neg2 b27) (neg2 b25) b74 b76 (neg2 b17) b18
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  exact u5x5 h.g17.c2240 b42 b45 b46 b71 b72

theorem d20028 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 158 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u6x0 (d20024 v h) (neg2 b158) b72 b41 b74 b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : v 4 := u5x0 (d19956 v h) b72 b41 b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b27 : v 27 := u5x0 (d20005 v h) b72 b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b75 : v 75 := u5x0 (d20014 v h) b72 b41 b74 b18
  have b76 : ¬ v 76 := u9x0 (d20015 v h) (neg2 b75) b19 b6 b26 b72 b85 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b2 : ¬ v 2 := u11x2 (d18481 v h) b5 (neg2 b4) b26 b19 b6 (neg2 b25) b74 b76 (neg2 b17) b18
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b69 : v 69 := u7x4 (d12372 v h) b72 b18 b71 b26 (neg2 b17) (neg2 b25)
  have b68 : ¬ v 68 := u4x0 (d19693 v h) b71 (neg2 b4) b2
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b14 : v 14 := u5x3 h.g11.c1144 b6 (neg2 b69) b74 b76
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b29 : ¬ v 29 := u4x1 h.g6.c547 (neg2 b27) (neg2 b43) (neg2 b45)
  have b30 : ¬ v 30 := u8x0 (d18492 v h) b230 b194 b122 (neg2 b43) (neg2 b27) (neg2 b25) (neg2 b3)
  exact u5x5 h.g14.c1677 b26 b29 b30 b31 b72

theorem d20029 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 5 ∨ ¬ v 43 ∨ ¬ v 158 ∨ v 76 ∨ ¬ v 75 ∨ ¬ v 27 ∨ ¬ v 4 ∨ v 72 ∨ v 154 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b79 : v 79 := u12x1 (d20027 v h) (neg2 b5) (neg2 b43) (neg2 b158) b76 (neg2 b75) (neg2 b27) (neg2 b4) b72 b154 b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b2 : ¬ v 2 := u12x0 (d20025 v h) (neg2 b5) (neg2 b43) (neg2 b158) b76 (neg2 b75) (neg2 b27) b26 b72 b154 b74 b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b88 : ¬ v 88 := u14x2 (d18521 v h) b72 (neg2 b5) (neg2 b75) (neg2 b43) b261 (neg2 b73) b26 (neg2 b27) (neg2 b25) b74 b76 (neg2 b3) b18
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b69 : v 69 := u5x1 h.g14.c1620 b26 b30 (neg2 b79) b72
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b71 : ¬ v 71 := u5x3 h.g11.c1141 b6 (neg2 b69) b74 b76
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  exact u16x16 (d18525 v h) b71 (neg2 b5) (neg2 b42) b30 b72 (neg2 b43) (neg2 b4) b2 b26 b6 (neg2 b27) (neg2 b25) b74 b76 (neg2 b17) b18

theorem d20030 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : v 4 := u5x0 (d19956 v h) b72 b41 b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b27 : v 27 := u5x0 (d20005 v h) b72 b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b75 : v 75 := u5x0 (d20014 v h) b72 b41 b74 b18
  have b76 : ¬ v 76 := u9x0 (d20015 v h) (neg2 b75) b19 b6 b26 b72 b85 b74 b18
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b43 : v 43 := u6x0 (d20024 v h) (neg2 b158) b72 b41 b74 b18
  have b5 : v 5 := u6x0 (d20028 v h) (neg2 b158) b72 b41 b74 b18
  have b2 : ¬ v 2 := u12x0 (d20025 v h) (neg2 b5) (neg2 b43) (neg2 b158) b76 (neg2 b75) (neg2 b27) b26 b72 b154 b74 b18
  have b73 : ¬ v 73 := u12x0 (d20029 v h) (neg2 b5) (neg2 b43) (neg2 b158) b76 (neg2 b75) (neg2 b27) (neg2 b4) b72 b154 b74 b18
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b30 : ¬ v 30 := u4x3 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27)
  have b29 : v 29 := u5x1 h.g14.c1677 b26 b30 b31 b72
  have b42 : ¬ v 42 := u16x2 (d18525 v h) b71 (neg2 b5) b30 b72 (neg2 b43) (neg2 b4) b2 b26 b6 (neg2 b27) (neg2 b25) b74 b76 (neg2 b17) b18
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  exact u5x5 h.g17.c2240 b42 b45 b46 b71 b72

theorem d20031 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b4 : v 4 := u5x0 (d19956 v h) b72 b41 b74 b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b27 : v 27 := u5x0 (d20005 v h) b72 b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b75 : v 75 := u5x0 (d20014 v h) b72 b41 b74 b18
  have b76 : ¬ v 76 := u9x0 (d20015 v h) (neg2 b75) b19 b6 b26 b72 b85 b74 b18
  have b118 : ¬ v 118 := u4x0 (d19831 v h) b76 (neg2 b25) b18
  have b158 : ¬ v 158 := u5x0 (d20030 v h) b72 b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b73 : v 73 := u7x0 (d19948 v h) (neg2 b27) (neg2 b2) b76 b26 b74 b18
  have b5 : v 5 := u11x0 (d18481 v h) (neg2 b4) (neg2 b2) b26 b19 b6 (neg2 b25) b74 b76 (neg2 b17) b18
  have b43 : v 43 := u11x6 (d18646 v h) b19 (neg2 b4) (neg2 b261) (neg2 b75) (neg2 b73) b6 b74 b76 (neg2 b3) b18
  have b42 : v 42 := u15x2 (d18504 v h) (neg2 b261) (neg2 b75) (neg2 b4) (neg2 b43) (neg2 b2) (neg2 b73) b26 (neg2 b27) (neg2 b25) b101 b118 b76 (neg2 b3) b18
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d20032 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 87 ∨ ¬ v 158 ∨ ¬ v 32 ∨ v 80 ∨ v 6 ∨ ¬ v 22 ∨ v 77 ∨ ¬ v 5 ∨ ¬ v 73 ∨ ¬ v 26 ∨ ¬ v 72 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b175 : ¬ v 175 := u3x0 h.g27.c3600 (neg2 b72) b12
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b125 : ¬ v 125 := u3x0 h.g24.c3280 (neg2 b87) b43
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b19 : v 19 := u10x4 (d19681 v h) b6 b197 b233 b125 (neg2 b73) (neg2 b72) (neg2 b158) (neg2 b70) b18
  have b11 : ¬ v 11 := u4x1 h.g0.c44 (neg2 b5) (neg2 b19) (neg2 b22)
  have b79 : ¬ v 79 := u6x0 (d7684 v h) b211 b247 b175 b30 b11
  have b8 : v 8 := u5x0 h.g11.c1202 b77 (neg2 b70) b79 (neg2 b72)
  have b33 : ¬ v 33 := u8x0 (d19050 v h) (neg2 b22) (neg2 b8) b80 b79 (neg2 b17) (neg2 b3) b77
  have b57 : ¬ v 57 := u7x0 (d19142 v h) (neg2 b8) b80 b79 (neg2 b17) (neg2 b3) b77
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b235 : ¬ v 235 := u4x1 (d17273 v h) b93 b233 b234
  have b50 : v 50 := u5x3 h.g35.c4453 b18 b127 b163 b235
  have b56 : v 56 := u5x3 h.g44.c6241 b24 b127 b163 b235
  exact u4x4 h.g6.c573 (neg2 b26) (neg2 b32) (neg2 b50) (neg2 b56)

theorem d20033 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 43 ∨ ¬ v 156 ∨ v 266 ∨ v 282 ∨ v 366 ∨ ¬ v 32 ∨ v 21 ∨ ¬ v 22 ∨ ¬ v 76 ∨ v 107 ∨ v 193 ∨ v 229 ∨ v 121 ∨ ¬ v 26 ∨ v 348 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b365 : ¬ v 365 := u2x0 h.g54.c7291 b148
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b23 : ¬ v 23 := u11x5 (d19065 v h) b4 b122 b192 b228 (neg2 b156) (neg2 b73) (neg2 b76) (neg2 b3) (neg2 b70) b18
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b252 : ¬ v 252 := u10x3 (d19850 v h) (neg2 b2) b122 (neg2 b43) (neg2 b156) (neg2 b76) (neg2 b26) b4 b74 b18
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b349 : v 349 := u4x3 (d17041 v h) b252 (neg2 b87) b348
  have b19 : ¬ v 19 := u4x0 h.g5.c436 (neg2 b22) (neg2 b43) (neg2 b46)
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b267 : ¬ v 267 := u3x0 h.g45.c6485 (neg2 b216) b23
  have b283 : ¬ v 283 := u3x0 h.g47.c6617 (neg2 b216) b23
  have b367 : ¬ v 367 := u3x0 h.g54.c7314 (neg2 b216) b23
  have b127 : v 127 := u3x0 (d17361 v h) b266 b267
  have b244 : ¬ v 244 := u6x0 (d17073 v h) b21 b367 b365 (neg2 b76) b366
  have b281 : ¬ v 281 := u3x0 h.g46.c6598 (neg2 b127) b19
  exact u5x5 (d16922 v h) b244 (neg2 b73) b282 b283 b281

end Cached8101.EightSquare
